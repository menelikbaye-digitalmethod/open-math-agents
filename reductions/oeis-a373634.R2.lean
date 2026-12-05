import OMAStatements.S_oeis_a373634

/-!
# Practical numbers plus ordinary 17-gonal numbers

Above 9314 a square divisor d² of 120n+169 forces a representation when
11 ≤ d and 30d⁴ ≤ n. Five explicit residue classes have representations
all the way down to 9315. For these five classes, the finite ranges are
checked from compact practical-number and polygonal-index witnesses.
The endpoint 9314 itself fails the representation test.

More generally, for s ≥ 4 the exceptions for one practical number plus
one ordinary s-gonal number have natural density zero precisely when
s is neither 0 nor 4 modulo 12. The obstruction is from Proposition
12(a) of Somu and Tran. None of the density assertions assumes finiteness.

References:
* Sai Teja Somu and Duc Van Khanh Tran, On Sums of Practical Numbers
  and Polygonal Numbers, Journal of Integer Sequences 27 (2024), 24.5.1,
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.html .
* OEIS A373634, https://oeis.org/A373634 .
* The finite endpoint witnesses come from @shakayami, PR #99503.
* The complete-divisor and product lemmas adapt work of @timzbinden08-afk,
  PR #34231. The binary density argument extends PR #131348.
-/

namespace PracticalPolygonal

/-- A congruence-preserving sequence with a preimage modulo each of two
coprime moduli has a preimage strictly below their product. -/
theorem lift_congruence (Q : ℕ → ℕ)
    (compatible : ∀ m u v : ℕ, u ≡ v [MOD m] → Q u ≡ Q v [MOD m])
    (A B u v n : ℕ) (ap : 0<A) (bp : 0<B) (cop : A.Coprime B)
    (uRoot : Q u ≡ n [MOD A]) (vRoot : Q v ≡ n [MOD B]) :
    ∃ k < A*B, Q k ≡ n [MOD A*B] := by
  let w := Nat.chineseRemainder cop u v
  exact ⟨w.val,Nat.chineseRemainder_lt_mul cop u v ap.ne' bp.ne',
    (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
      ⟨(compatible A _ _ w.property.1).trans uRoot,(compatible B _ _ w.property.2).trans vRoot⟩⟩

/-- Nat subtraction after multiplication by the index agrees with ring
subtraction when B ≤ A. The index zero is handled separately. -/
theorem cast_polynomial (A B : ℕ) (le : B≤A) (m u : ℕ) :
    ((u*(A*u-B):ℕ):ZMod m)=(u:ZMod m)*(A*u-B) := by
  cases u with
  | zero => simp
  | succ u =>
    have suble : B≤A*(u+1) := le.trans (Nat.le_mul_of_pos_right _ (by omega))
    push_cast [Nat.cast_sub suble]; ring

theorem polynomial_compatible (A B : ℕ) (le : B≤A) (m u v : ℕ) (h : u ≡ v [MOD m]) :
    u*(A*u-B) ≡ v*(A*v-B) [MOD m] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_polynomial A B le,cast_polynomial A B le,(ZMod.natCast_eq_natCast_iff ..).mpr h]

/-- With an even quadratic coefficient and an odd linear coefficient the
quadratic permutes all residues modulo each power of two. -/
theorem root_binary (A B : ℕ) (le : B≤A) (evenA : Even A) (oddB : Odd B)
    (a n : ℕ) : ∃ u : ℕ, u*(A*u-B) ≡ n [MOD 2^a] := by
  let M := 2^a
  let : NeZero M := ⟨by dsimp [M]; positivity⟩
  let f (x : ZMod M) := x*(A*x-B)
  have inj : Function.Injective f := by
    intro x y eq
    let z : ℤ := (A:ℤ)*((x+y).val:ℤ)-B
    obtain ⟨d,hd⟩ := evenA
    obtain ⟨c,hc⟩ := oddB
    have unit2 : IsCoprime z 2 := by
      refine ⟨1,(c:ℤ)+1-(d:ℤ)*(x+y).val,?_⟩
      dsimp [z]; rw [hd,hc]; push_cast; ring
    have unit := (ZMod.coe_int_isUnit_iff_isCoprime z M).mpr
      (show IsCoprime z (M:ℤ) by dsimp [M]; exact_mod_cast unit2.pow_right (n:=a)).symm
    have cz : (z:ZMod M)=A*(x+y)-B := by dsimp [z]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [cz] at unit
    apply unit.mul_left_cancel
    dsimp [f] at eq
    linear_combination eq
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj (n:ZMod M)
  refine ⟨x.val,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  change ((x.val*(A*x.val-B):ℕ):ZMod M)=n
  simpa only [cast_polynomial A B le,ZMod.natCast_zmod_val] using hx

end PracticalPolygonal

/- The complete-divisor and product lemmas are adapted from @timzbinden08-afk,
proofs/oeis-a373421.R1.H2.R1.H1.lean, under the upstream Apache-2.0 license.
Margenstern's product lemma is also Lemma 4 in Somu and Tran (2024). -/
namespace PracticalPolygonal
open OMA.S_oeis_a373634

/-- Every number up to the total of a complete finset is a sum of some of its elements. -/
lemma complete_subsetSum (S : Finset ℕ) (hS : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y)) :
    ∀ N ≤ ∑ y ∈ S, y, ∃ T ⊆ S, ∑ y ∈ T, y = N := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro N hN
    exact ⟨∅, Finset.empty_subset _, by simp at hN ⊢; omega⟩
  | insert M S hlt ih =>
    have hMS : M ∉ S := fun h => lt_irrefl _ (hlt M h)
    have hS' : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y) := by
      intro x hx
      have h1 := hS x (Finset.mem_insert_of_mem hx)
      have hxM := hlt x hx
      rwa [Finset.filter_insert, if_neg (by omega)] at h1
    have hM := hS M (Finset.mem_insert_self M S)
    rw [Finset.filter_insert, if_neg (lt_irrefl M), Finset.filter_true_of_mem hlt] at hM
    intro N hN
    rw [Finset.sum_insert hMS] at hN
    by_cases h : N ≤ ∑ y ∈ S, y
    · obtain ⟨T, hT, hsum⟩ := ih hS' N h
      exact ⟨T, hT.trans (Finset.subset_insert M S), hsum⟩
    · obtain ⟨T, hT, hsum⟩ := ih hS' (N - M) (by omega)
      refine ⟨insert M T, Finset.insert_subset_insert M hT, ?_⟩
      have hMT : M ∉ T := fun h => hMS (hT h)
      rw [Finset.sum_insert hMT, hsum]
      omega

/-- The divisors of a practical number form a complete finset. -/
lemma complete_divisors {m : ℕ} (hm : IsPractical m) : (∀ x ∈ m.divisors, x ≤ 1 + ∑ y ∈ m.divisors.filter (· < x), y) := by
  intro x hx
  have hxm : x ≤ m := Nat.divisor_le hx
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hx
  obtain ⟨T, hT, hsum⟩ := hm.2 (x - 1) (by omega)
  have hsub : T ⊆ m.divisors.filter (· < x) := by
    intro d hd
    rw [Finset.mem_filter]
    refine ⟨hT hd, ?_⟩
    have hdle : d ≤ ∑ i ∈ T, i := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    omega
  have h2 : ∑ i ∈ T, i ≤ ∑ y ∈ m.divisors.filter (· < x), y :=
    Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  omega

/-- A practical number represents every number up to the sum of its divisors. -/
lemma practical_subsetSum_sigma {m : ℕ} (hm : IsPractical m) {N : ℕ}
    (hN : N ≤ ∑ d ∈ m.divisors, d) : ∃ T ⊆ m.divisors, ∑ d ∈ T, d = N :=
  complete_subsetSum _ (complete_divisors hm) N hN

/-- Margenstern's lemma: if `m` is practical and `0 < n ≤ σ(m) + 1` then `m * n` is practical. -/
lemma practical_mul {m n : ℕ} (hm : IsPractical m) (hn0 : 0 < n)
    (hn : n ≤ ∑ d ∈ m.divisors, d + 1) : IsPractical (m * n) := by
  have hmn : 0 < m * n := Nat.mul_pos hm.1 hn0
  refine ⟨hmn, ?_⟩
  intro N hN
  rcases eq_or_lt_of_le hN with rfl | hN
  · exact ⟨{m*n},Finset.singleton_subset_iff.mpr (Nat.mem_divisors_self _ hmn.ne'),by simp⟩
  have hr : N % n < n := Nat.mod_lt _ hn0
  have hq : N / n < m := (Nat.div_lt_iff_lt_mul hn0).mpr hN
  obtain ⟨R, hR, hRs⟩ := practical_subsetSum_sigma hm (N := N % n) (by omega)
  obtain ⟨Q, hQ, hQs⟩ := hm.2 (N / n) hq.le
  refine ⟨R ∪ Q.image (n * ·), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Nat.mem_divisors.mpr
        ⟨Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors (hR hx)) n, hmn.ne'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      refine Nat.mem_divisors.mpr ⟨?_, hmn.ne'⟩
      rw [Nat.mul_comm m n]
      exact Nat.mul_dvd_mul_left n (Nat.dvd_of_mem_divisors (hQ hd))
  · have hdisj : Disjoint R (Q.image (n * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxR hxQ
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hxQ
      have hd0 : 0 < d := Nat.pos_of_mem_divisors (hQ hd)
      have h1 : n * d ≤ N % n := by
        rw [← hRs]; exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hxR
      have h2 : n ≤ n * d := Nat.le_mul_of_pos_right n hd0
      omega
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hn0 h),
      ← Finset.mul_sum, hRs, hQs]
    have := Nat.div_add_mod N n
    omega

lemma practical_one : IsPractical 1 := by
  refine ⟨by decide,?_⟩
  intro m hm
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl|rfl
  · exact ⟨∅,Finset.empty_subset _,by simp⟩
  · exact ⟨{1},by simp,by simp⟩

lemma one_le_sigma {m : ℕ} (hm : 0 < m) : 1 ≤ ∑ d ∈ m.divisors, d :=
  Finset.single_le_sum (f := fun d => d) (fun i _ => Nat.zero_le i)
    (Nat.one_mem_divisors.mpr hm.ne')

lemma practical_two_pow (a : ℕ) : IsPractical (2 ^ a) := by
  induction a with
  | zero => simpa using practical_one
  | succ a ih =>
    rw [pow_succ]
    exact practical_mul ih (by norm_num) (by have := one_le_sigma ih.1; omega)

/-- Scaling every divisor of m by k gives distinct divisors of k*m. -/
theorem sigma_mul_lower (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    k * (∑ d ∈ m.divisors, d) ≤ ∑ d ∈ (k*m).divisors, d := by
  let S := m.divisors.image (k * ·)
  have sub : S ⊆ (k*m).divisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors hd),
      (Nat.mul_pos hk hm).ne'⟩
  have H := Finset.sum_le_sum_of_subset (f:=fun x : ℕ => x) sub
  dsimp [S] at H
  rwa [Finset.sum_image (fun x _ y _ eq => Nat.eq_of_mul_eq_mul_left hk eq),
    ← Finset.mul_sum] at H


end PracticalPolygonal

namespace PracticalPolygonal
open OMA.S_oeis_a373634

/-- One odd divisor with a large enough divisor sum and a polynomial preimage
is sufficient to represent every large integer in the same residue class. -/
theorem abundant_progression (Q : ℕ → ℕ) (C : ℕ) (cp : 0<C) (growth : ∀ u, Q u ≤ C*u^2)
    (compatible : ∀ m u v : ℕ, u ≡ v [MOD m] → Q u ≡ Q v [MOD m])
    (b w : ℕ) (base : 1<b) (wp : 0<w) (pr_scale : ∀ a, IsPractical (w*b^a))
    (onto : ∀ a n : ℕ, ∃ u : ℕ, Q u ≡ n [MOD w*b^a])
    (D : ℕ) (pos : 0<D) (cw : w.Coprime D) (cb : b.Coprime D)
    (abundant : (b^2*C)*D ≤ ∑ d ∈ D.divisors,d) (n : ℕ)
    (large : C*(w*D)^2*(b^2)^D ≤ n) (v : ℕ) (root : Q v ≡ n [MOD D]) :
    ∃ y k : ℕ, IsPractical y ∧ y+Q k=n := by
  let B := C*(w*D)^2
  let a := Nat.log (b^2) (n/B)
  have bp : 0<B := by dsimp [B]; positivity
  have bpos : 0<b := by omega
  have b2 : 1<b^2 := by nlinarith only [base]
  have L : (b^2)^D ≤ n/B := (Nat.le_div_iff_mul_le bp).mpr (by simpa only [B,Nat.mul_comm] using large)
  have le := Nat.le_log_of_pow_le b2 L
  change D ≤ a at le
  have qp : 0<n/B := (pow_pos (pow_pos bpos _) D).trans_le L
  have low := (Nat.le_div_iff_mul_le bp).mp (Nat.pow_log_le_self (b^2) qp.ne')
  have high := (Nat.div_lt_iff_lt_mul bp).mp (Nat.lt_pow_succ_log_self b2 (n/B))
  change (b^2)^a*B ≤ n at low
  change n < (b^2)^(a+1)*B at high
  let t := w*b^a*D
  have tp : 0<t := by dsimp [t]; positivity
  have sc : (b^2)^a=(b^a)^2 := by rw [←pow_mul,Nat.mul_comm 2 a,pow_mul]
  rw [sc] at low
  rw [pow_succ,sc] at high
  have tlo : C*t^2 ≤ n := by dsimp [t,B] at *; nlinarith only [low]
  have thi : n ≤ (b^2*C)*t^2 := by dsimp [t,B] at *; nlinarith only [high]
  obtain ⟨u,hu⟩ := onto a n
  obtain ⟨k,kl,kh⟩ := lift_congruence Q compatible (w*b^a) D u v n (by positivity) pos
    (cw.mul_left (cb.pow_left a)) hu root
  change k < t at kl
  have ss := Nat.pow_lt_pow_left kl (by decide : 2≠0)
  have klow : Q k<n := by
    exact (growth k).trans_lt ((Nat.mul_lt_mul_of_pos_left ss cp).trans_le tlo)
  obtain ⟨y,hy⟩ := (Nat.modEq_iff_dvd' klow.le).mp kh
  have eq : t*y+Q k=n := by change n-Q k=t*y at hy; omega
  have yp : 0<y := by
    cases y with
    | zero => exact (klow.ne (by simpa using eq)).elim
    | succ y => exact Nat.succ_pos _
  have pr := pr_scale a
  have sigma := Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self _ pr.1.ne')
  have ap : 0<w*b^a := by positivity
  have enough : D≤w*b^a := le.trans ((Nat.lt_pow_self base).le.trans (Nat.le_mul_of_pos_left _ wp))
  have pract : IsPractical t := practical_mul pr pos (by omega)
  have big := sigma_mul_lower (w*b^a) D ap pos
  have dilate := Nat.mul_le_mul_left (w*b^a) abundant
  have tsig : (b^2*C)*t ≤ ∑ d ∈ t.divisors,d := by dsimp [t]; nlinarith only [big,dilate]
  have product := Nat.mul_le_mul_left t tsig
  have bound : y ≤ ∑ d ∈ t.divisors,d := Nat.le_of_mul_le_mul_left (by nlinarith only [eq,thi,product,Nat.zero_le (Q k)]) tp
  exact ⟨t*y,k,practical_mul pract yp (by omega),eq⟩

end PracticalPolygonal

namespace PracticalPolygonal
open OMA.S_oeis_a373634

/-- For every selected prime p dividing D, the distinct divisors D/p
contribute a reciprocal weight of 1/p to the abundancy of D. -/
theorem reciprocal_divisors (D : ℕ) (hd : 0<D) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p ∣ D) :
    (D:ℝ)*(∑ p ∈ s, 1/(p:ℝ)) ≤ (↑(∑ d ∈ D.divisors,d):ℝ) := by
  classical
  have mult (p : ℕ) (mem : p ∈ s) : D/p*p=D := Nat.div_mul_cancel (hs p mem)
  have positive (p : ℕ) (mem : p ∈ s) : 0<D/p :=
    Nat.div_pos (Nat.le_of_dvd hd (hs p mem)) (Nat.pos_of_dvd_of_pos (hs p mem) hd)
  have inj : Set.InjOn (fun p => D/p) (↑s : Set ℕ) := by
    intro p hp q hq eq
    have H := (mult p hp).trans (mult q hq).symm
    change D/p=D/q at eq
    rw [←eq] at H
    exact Nat.eq_of_mul_eq_mul_left (positive p hp) H
  have sub : s.image (fun p => D/p) ⊆ D.divisors := by
    intro d mem
    obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp mem
    exact Nat.mem_divisors.mpr ⟨⟨p,(mult p h).symm⟩,hd.ne'⟩
  have H := Finset.sum_le_sum_of_subset (f:=fun d : ℕ => d) sub
  rw [Finset.sum_image (fun _ a _ b eq => inj a b eq)] at H
  rw [Finset.mul_sum]
  calc
    _ = ∑ p ∈ s, ((D/p:ℕ):ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [mul_one_div,Nat.cast_div (hs p hp) (by exact_mod_cast (Nat.pos_of_dvd_of_pos (hs p hp) hd).ne' : (p:ℝ)≠0)]
    _ ≤ _ := by exact_mod_cast H

/-- Combine one preimage modulo each of a finite set of distinct primes. -/
theorem roots_for_product (Q : ℕ → ℕ) (compatible : ∀ m u v : ℕ, u ≡ v [MOD m] → Q u ≡ Q v [MOD m])
    (s : Finset ℕ) (n : ℕ) (prime : ∀ p ∈ s, Nat.Prime p)
    (roots : ∀ p ∈ s, ∃ u : ℕ, Q u ≡ n [MOD p]) :
    ∃ k : ℕ, Q k ≡ n [MOD ∏ p ∈ s,p] := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp [Nat.ModEq,Nat.mod_one]⟩
  | @insert p s fresh ih =>
    have pprime := prime p (Finset.mem_insert_self ..)
    have sp (q : ℕ) (h : q ∈ s) := prime q (Finset.mem_insert_of_mem h)
    obtain ⟨k,hk⟩ := ih sp (fun q h => roots q (Finset.mem_insert_of_mem h))
    obtain ⟨v,hv⟩ := roots p (Finset.mem_insert_self ..)
    let M := ∏ q ∈ s,q
    have mp : 0<M := Finset.prod_pos (fun q h => (sp q h).pos)
    let : NeZero (p*M) := ⟨(Nat.mul_pos pprime.pos mp).ne'⟩
    have cop : p.Coprime M := Nat.Coprime.prod_right (fun q h => (Nat.coprime_primes pprime (sp q h)).mpr (by rintro rfl; exact fresh h))
    obtain ⟨w,_,hit⟩ := lift_congruence Q compatible p M v k n pprime.pos mp cop hv hk
    exact ⟨w,by rwa [Finset.prod_insert fresh]⟩

end PracticalPolygonal

namespace PracticalPolygonal
open OMA.S_oeis_a373634

/-- Arbitrarily far out, a finite block of primes has any prescribed
total reciprocal mass. The bound for a single interval is Mathlib's
elementary proof of Euler's prime reciprocal sum theorem. -/
theorem large_prime_block (k m : ℕ) : ∃ s : Finset ℕ,
    (∀ p ∈ s, p.Prime ∧ k ≤ p) ∧ (m:ℝ)/2 ≤ ∑ p ∈ s,(1/(p:ℝ)) := by
  induction m with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨s,hs,prev⟩ := ih
    let T := max k (s.sup id+1)
    let B := (4^(T.primesBelow.card+1)).succ.primesBelow \ T.primesBelow
    have block : 1/2 ≤ ∑ p ∈ B,(1/(p:ℝ)) := one_half_le_sum_primes_ge_one_div T
    have spec (p : ℕ) (h : p ∈ B) : p.Prime ∧ T ≤ p := by
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp h
      have hp := Nat.prime_of_mem_primesBelow h1
      exact ⟨hp,by by_contra! small; exact h2 (Nat.mem_primesBelow.mpr (by tauto))⟩
    have dis : Disjoint s B := by
      apply Finset.disjoint_left.mpr
      intro p h hB
      have hi : p ≤ s.sup id := Finset.le_sup (f:=id) h
      have lo := (spec p hB).2
      dsimp [T] at lo; omega
    refine ⟨s ∪ B,?_,?_⟩
    · intro p h
      rcases Finset.mem_union.mp h with a|b
      · exact hs p a
      · exact ⟨(spec p b).1,(le_max_left ..).trans (spec p b).2⟩
    · rw [Finset.sum_union dis]; push_cast; linarith

/-- If a family of scores has average at least two fifths of its maximum,
at least a fifth of the family reaches one fifth of that maximum. -/
theorem many_above {α : Type*} [Fintype α] (S : ℝ) (pos : 0<S)
    (f : α → ℝ) (bounded : ∀ x, f x ≤ S)
    (mass : 2*(Fintype.card α:ℝ)*S ≤ 5*∑ x, f x) :
    ∃ good : Finset α, Fintype.card α ≤ 5*good.card ∧ ∀ x ∈ good, S ≤ 5*f x := by
  classical
  let G := Finset.univ.filter fun x => S ≤ 5*f x
  have yes (x : α) : x ∈ G ↔ S ≤ 5*f x := by simp [G]
  have h₁ := Finset.sum_le_sum (s:=G) (fun (i : α) (_ : i ∈ G) => bounded i)
  have h₂ := Finset.sum_le_sum (s:=Gᶜ) (fun (i : α) (hi : i ∈ Gᶜ) =>
    show f i ≤ S/5 by have h := mt (yes i).mpr (Finset.mem_compl.mp hi); linarith)
  simp only [Finset.sum_const,nsmul_eq_mul] at h₁ h₂
  have split := Finset.sum_add_sum_compl G f
  have hcard : ((Gᶜ.card : ℕ) : ℝ)+(G.card : ℝ)=Fintype.card α := by
    exact_mod_cast Finset.card_compl_add_card G
  refine ⟨G,?_,fun x h => (yes x).mp h⟩
  by_contra! small
  have small' : (5:ℝ)*G.card < Fintype.card α := by exact_mod_cast small
  nlinarith only [h₁,h₂,split,mass,congrArg (·*S) hcard,
    mul_lt_mul_of_pos_right small' pos,mul_nonneg (Nat.cast_nonneg (α:=ℝ) G.card) pos.le]

end PracticalPolygonal

namespace PracticalPolygonal

theorem residue_sum (p : ℕ) [NeZero p] (f : ZMod p → ℝ) :
    ∑ x, f x = ∑ i ∈ Finset.range p, f i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => f i)]
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    apply Finset.sum_congr rfl
    intro x _
    exact congrArg f (ZMod.natCast_zmod_val x).symm

/-- Every p-periodic indicator has exactly k times its one-period sum in
the first k*p integers. -/
theorem fiber_sum (p k : ℕ) [NeZero p] (A : Finset (ZMod p)) :
    (∑ i ∈ Finset.range (k*p), if (i : ZMod p) ∈ A then (1:ℝ) else 0)=k*A.card := by
  classical
  have base : (∑ i ∈ Finset.range p, if (i:ZMod p) ∈ A then (1:ℝ) else 0)=A.card := by
    rw [←residue_sum p (fun x => if x ∈ A then (1:ℝ) else 0)]
    simp
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih]
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add,base,Nat.cast_succ]
    ring

/-- A block of prime moduli gives, for at least one fifth of its residue
classes, a large total reciprocal weight of primes with a preimage. -/
theorem block_score (Q : ℕ → ℕ) (K T₀ : ℕ) (tpos : 0<T₀)
    (images : ∀ p : ℕ, p.Prime → K ≤ p → ∃ A : Finset (ZMod p),
      2*p ≤ 5*A.card ∧ ∀ v ∈ A, ∃ u : ℕ, (Q u : ZMod p)=v)
    (s : Finset ℕ) (prime : ∀ p ∈ s, p.Prime ∧ K ≤ p)
    (weight : 5*(T₀:ℝ) ≤ ∑ p ∈ s, 1/(p:ℝ)) :
    ∃ good : Finset (ZMod (∏ p ∈ s,p)), (∏ p ∈ s,p) ≤ 5*good.card ∧
      ∀ x ∈ good, ∃ T ⊆ s, (T₀:ℝ) ≤ ∑ p ∈ T, 1/(p:ℝ) ∧
        ∀ p ∈ T, ∃ u : ℕ, Q u ≡ x.val [MOD p] := by
  classical
  let M := ∏ p ∈ s,p
  have mp : 0 < M := Finset.prod_pos (fun p hp => (prime p hp).1.pos)
  let : NeZero M := ⟨mp.ne'⟩
  have per (p : ℕ) : ∃ A : Finset (ZMod p), p ∈ s →
      2*p ≤ 5*A.card ∧ ∀ v ∈ A, ∃ u : ℕ, ((Q u:ℕ):ZMod p)=v := by
    by_cases hp : p ∈ s
    · obtain ⟨A,h⟩ := images p (prime p hp).1 (prime p hp).2
      exact ⟨A,fun _ => h⟩
    · exact ⟨∅,fun h => (hp h).elim⟩
  choose A ha using per
  let T (v : ZMod M) := s.filter fun p => (v.val:ZMod p) ∈ A p
  let W := ∑ p ∈ s, 1/(p:ℝ)
  let f (v : ZMod M) := ∑ p ∈ T v, 1/(p:ℝ)
  have small (v : ZMod M) : f v ≤ W := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset ..) (fun _ _ _ => by positivity)
  have per_mass (p : ℕ) (hp : p ∈ s) :
      2*(M:ℝ) ≤ 5*∑ v : ZMod M, if (v.val:ZMod p) ∈ A p then (1:ℝ) else 0 := by
    have P := (prime p hp).1
    let : NeZero p := ⟨P.ne_zero⟩
    have div : p ∣ M := Finset.dvd_prod_of_mem id hp
    have eq := Nat.div_mul_cancel div
    rw [residue_sum M]
    have same (i : ℕ) (hi : i ∈ Finset.range M) : (i:ZMod M).val=i := by
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
    have replace_items : (∑ i ∈ Finset.range M, if ((i:ZMod M).val:ZMod p) ∈ A p then (1:ℝ) else 0) =
        ∑ i ∈ Finset.range M, if (i:ZMod p) ∈ A p then (1:ℝ) else 0 :=
      Finset.sum_congr rfl (fun i hi => by rw [same i hi])
    rw [replace_items]
    have count := fiber_sum p (M/p) (A p)
    rw [eq] at count
    rw [count]
    have local_bound : (2:ℝ)*p ≤ 5*(A p).card := by exact_mod_cast (ha p hp).1
    have prod := mul_le_mul_of_nonneg_left local_bound (by positivity : (0:ℝ)≤(M/p:ℕ))
    have ident : ((M/p:ℕ):ℝ)*p=M := by exact_mod_cast eq
    nlinarith only [prod,ident]
  have total : 2*(Fintype.card (ZMod M):ℝ)*W ≤ 5*∑ v : ZMod M, f v := by
    have sing (v : ZMod M) : f v=∑ p ∈ s,(if (v.val:ZMod p) ∈ A p then (1:ℝ) else 0)*(1/(p:ℝ)) := by
      simp [f,T,Finset.sum_filter,ite_mul]
    simp_rw [sing]
    rw [Finset.sum_comm,ZMod.card]
    dsimp only [W]
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    rw [←Finset.sum_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (per_mass p hp) (by positivity)
  have positive : (0:ℝ)<T₀ := by exact_mod_cast tpos
  have Wpos : 0<W := (show 0 < 5*(T₀:ℝ) by positivity).trans_le weight
  obtain ⟨G,card,big⟩ := many_above W Wpos f small total
  refine ⟨G,by rwa [ZMod.card] at card,?_⟩
  intro x hx
  refine ⟨T x,Finset.filter_subset ..,?_,?_⟩
  · have := big x hx
    change 5*(T₀:ℝ) ≤ W at weight; change (T₀:ℝ) ≤ f x; linarith
  · intro p hp
    obtain ⟨mem,inside⟩ := Finset.mem_filter.mp hp
    obtain ⟨u,res⟩ := (ha p mem).2 _ inside
    exact ⟨u,(ZMod.natCast_eq_natCast_iff ..).mp res⟩

end PracticalPolygonal

namespace PracticalPolygonal
open OMA.S_oeis_a373634

/-- Independently of an earlier modulus, a block of fresh primes rules out
at least a fifth of all residue classes as large exceptional integers. -/
theorem block_sieve (Q : ℕ → ℕ) (C : ℕ) (cp : 0<C) (growth : ∀ u, Q u ≤ C*u^2)
    (compatible : ∀ m u v : ℕ, u ≡ v [MOD m] → Q u ≡ Q v [MOD m])
    (b w : ℕ) (base : 1<b) (wp : 0<w) (pr_scale : ∀ a, IsPractical (w*b^a))
    (onto : ∀ a n : ℕ, ∃ u : ℕ, Q u ≡ n [MOD w*b^a])
    (K : ℕ) (images : ∀ p : ℕ, p.Prime → K ≤ p → ∃ A : Finset (ZMod p),
      2*p ≤ 5*A.card ∧ ∀ v ∈ A, ∃ u : ℕ, (Q u : ZMod p)=v)
    (E : ℕ → Prop) (cover : ∀ u y : ℕ, IsPractical y → ¬ E (y+Q u))
    (R : ℕ) (rp : 0<R) :
    ∃ M C : ℕ, ∃ bad : Finset (ZMod M), 0<M ∧ R.Coprime M ∧
      5*bad.card ≤ 4*M ∧ ∀ n : ℕ, C ≤ n → E n → (n:ZMod M) ∈ bad := by
  classical
  obtain ⟨s,hs,mass⟩ := large_prime_block (max (R+1) (max (max (w+1) (b+1)) K)) (10*(b^2*C))
  have prime (p : ℕ) (hp : p ∈ s) := (hs p hp).1
  have high (p : ℕ) (hp : p ∈ s) : K ≤ p := (le_max_right (max (w+1) (b+1)) K).trans ((le_max_right ..).trans (hs p hp).2)
  let M := ∏ p ∈ s,p
  have mp : 0<M := Finset.prod_pos fun p hp => (prime p hp).pos
  let : NeZero M := ⟨mp.ne'⟩
  have safe : R.Coprime M := Nat.Coprime.prod_right (fun p hp => by
    apply Nat.Coprime.symm
    apply (prime p hp).coprime_iff_not_dvd.mpr
    intro h
    have le := Nat.le_of_dvd rp h
    have sizes := (hs p hp).2
    omega)
  have bpos : 0<b := by omega
  have enough : 5*((b^2*C:ℕ):ℝ) ≤ ∑ p ∈ s, 1/(p:ℝ) := by push_cast at mass ⊢; linarith
  obtain ⟨G,card,class_data⟩ := block_score Q K (b^2*C) (by positivity) images s (fun p h => ⟨prime p h,high p h⟩) enough
  change M ≤ 5*G.card at card
  refine ⟨M,C*(w*M)^2*(b^2)^M,Gᶜ,mp,safe,?_,?_⟩
  · rw [Finset.card_compl,ZMod.card]; omega
  · intro n large fail
    apply Finset.mem_compl.mpr
    intro inside
    obtain ⟨T,sub,weight,lifts⟩ := class_data (n:ZMod M) inside
    let D := ∏ p ∈ T,p
    have dp : 0<D := Finset.prod_pos fun p h => (prime p (sub h)).pos
    have selected (p : ℕ) (h : p ∈ T) : p ∣ D := Finset.dvd_prod_of_mem id h
    have divides : D ∣ M := Finset.prod_dvd_prod_of_subset T s id sub
    have le := Nat.le_of_dvd mp divides
    have avoid (v : ℕ) (positive : 0<v) (small : v ≤ max w b) : v.Coprime D :=
      Nat.Coprime.prod_right (fun p h => (prime p (sub h)).coprime_iff_not_dvd.mpr (by
        intro d
        have bound := Nat.le_of_dvd positive d
        have large := (hs p (sub h)).2
        omega) |>.symm)
    have sig := reciprocal_divisors D dp T selected
    have gain := mul_le_mul_of_nonneg_left weight (by positivity : (0:ℝ)≤D)
    have abundance : (b^2*C)*D ≤ ∑ d ∈ D.divisors,d := by
      exact_mod_cast (show ((b^2*C:ℕ):ℝ)*D ≤ (↑(∑ d ∈ D.divisors,d):ℝ) by linarith [mul_comm (D:ℝ) ((b^2*C:ℕ):ℝ)])
    obtain ⟨u,root⟩ := roots_for_product Q compatible T n (fun p h => prime p (sub h)) (fun p h => by
      obtain ⟨k,hit⟩ := lifts p h
      rw [ZMod.val_natCast] at hit
      exact ⟨k,hit.trans ((Nat.mod_modEq ..).of_dvd ((selected p h).trans divides))⟩)
    have threshold : C*(w*D)^2*(b^2)^D ≤ n := by
      apply le_trans _ large
      gcongr
      exact Nat.one_le_pow _ _ (by omega)
    obtain ⟨y,k,pr,h⟩ := abundant_progression Q C cp growth compatible b w base wp pr_scale onto D dp (avoid w wp (le_max_left ..)) (avoid b bpos (le_max_right ..)) abundance n threshold u root
    exact cover k y pr (h.symm ▸ fail)

end PracticalPolygonal

namespace PracticalPolygonal
open OMA.S_oeis_a373634
open Classical

variable (E : ℕ → Prop)
variable (blocks : ∀ R : ℕ, 0<R →
    ∃ M C : ℕ, ∃ bad : Finset (ZMod M), 0<M ∧ R.Coprime M ∧
      5*bad.card ≤ 4*M ∧ ∀ n : ℕ, C ≤ n → E n → (n:ZMod M) ∈ bad)
include blocks

/-- A finite sieve of k disjoint prime blocks confines every sufficiently large exception
to at most (4/5)^k of the residue classes of a single modulus. -/
theorem sieve_modulus (k : ℕ) : ∃ M C : ℕ, ∃ bad : Finset (ZMod M),
    0 < M ∧ 5^k*bad.card ≤ 4^k*M ∧
    ∀ n : ℕ, C ≤ n → E n → (n : ZMod M) ∈ bad := by
  classical
  induction k with
  | zero =>
    exact ⟨1,0,Finset.univ,by decide,by simp,fun _ _ _ => Finset.mem_univ _⟩
  | succ k ih =>
    obtain ⟨M,C,bad,Mpos,bound,covers⟩ := ih
    obtain ⟨P,D,other,positive,cop,count,coverOther⟩ := blocks M Mpos
    let e := ZMod.chineseRemainder cop
    let both := (bad ×ˢ other).map e.symm.toEquiv.toEmbedding
    refine ⟨M*P,max C D,both,Nat.mul_pos Mpos positive,?_,?_⟩
    · have H := Nat.mul_le_mul bound count
      simpa only [both,Finset.card_map,Finset.card_product,pow_succ,mul_assoc,mul_left_comm,mul_comm] using H
    · intro n large exc
      apply Finset.mem_map.mpr
      refine ⟨((n : ZMod M),(n : ZMod P)),Finset.mem_product.mpr
        ⟨covers n ((le_max_left ..).trans large) exc,coverOther n ((le_max_right ..).trans large) exc⟩,?_⟩
      change e.symm ((n : ZMod M),(n : ZMod P))=(n : ZMod (M*P))
      apply e.injective
      rw [e.apply_symm_apply,map_natCast]
      rfl

/-- A bound for the exceptional count with an additive constant independent of x. -/
theorem sieve_count (k : ℕ) : ∃ B : ℕ, ∀ x : ℕ,
    5^k*(((Finset.range x).filter (fun n => E n)).card) ≤ 4^k*x+B := by
  classical
  obtain ⟨M,C,bad,Mpos,bound,covers⟩ := sieve_modulus E blocks k
  let : NeZero M := ⟨Mpos.ne'⟩
  refine ⟨5^k*(C+bad.card),?_⟩
  intro x
  let A := (Finset.range x).filter (fun n => E n)
  let early := A.filter (fun n => n < C)
  let late := A.filter (fun n => ¬ n < C)
  have total : (((Finset.range x).filter (fun n => E n)).card)=early.card+late.card := by
    exact (Finset.card_filter_add_card_filter_not ..).symm
  have first : early.card ≤ C := by
    exact (Finset.card_le_card (show early ⊆ Finset.range C from fun n hn =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hn).2)).trans_eq (Finset.card_range _)
  let box := bad ×ˢ (Finset.range (x/M+1))
  let code (n : ℕ) := ((n : ZMod M),n/M)
  have membership (n : ℕ) (hn : n ∈ late) : code n ∈ box := by
    obtain ⟨a,small⟩ := Finset.mem_filter.mp hn
    obtain ⟨range,exc⟩ := Finset.mem_filter.mp a
    have less := Finset.mem_range.mp range
    exact Finset.mem_product.mpr ⟨covers n (by omega) exc,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right less.le))⟩
  have unique : Function.Injective code := by
    intro a b eq
    have E := (ZMod.natCast_eq_natCast_iff a b M).mp (congrArg Prod.fst eq)
    have Q : a/M=b/M := congrArg Prod.snd eq
    change a%M=b%M at E
    have A := Nat.mod_add_div a M
    have B := Nat.mod_add_div b M
    rw [Q,E] at A
    omega
  have last : late.card ≤ bad.card*(x/M+1) := by
    have sub : late.map (⟨code,unique⟩ : ℕ ↪ ZMod M × ℕ) ⊆ box := by
      intro t ht
      obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp ht
      exact membership _ hn
    simpa only [box,Finset.card_map,Finset.card_product,Finset.card_range] using Finset.card_le_card sub
  have quotient : 5^k*bad.card*(x/M) ≤ 4^k*x := by
    calc
      _ ≤ 4^k*M*(x/M) := Nat.mul_le_mul_right _ bound
      _ = 4^k*(x/M*M) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  rw [total]
  calc
    _ ≤ 5^k*(C+bad.card*(x/M+1)) := Nat.mul_le_mul_left _ (Nat.add_le_add first last)
    _ = 5^k*bad.card*(x/M)+5^k*(C+bad.card) := by ring
    _ ≤ _ := Nat.add_le_add_right quotient _

/-- In the tail the proportion of exceptions is at most 1/d, for every
positive denominator d. This formulation uses only natural numbers. -/
theorem exception_fraction (d : ℕ) : ∃ N : ℕ, ∀ x : ℕ, N ≤ x → d*(((Finset.range x).filter (fun n => E n)).card) ≤ x := by
  have power (i : ℕ) : (i+1)*4^(4*i) ≤ 5^(4*i) := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [Nat.mul_succ, pow_add, pow_add]
      calc
        _ ≤ ((i+1)*4^(4*i))*5^4 := by
          have h : (i+1+1)*4^4 ≤ (i+1)*5^4 := by omega
          simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_right (4^(4*i)) h
        _ ≤ _ := Nat.mul_le_mul_right _ ih
  let k := 4*d
  have gap : d*4^k+1 ≤ 5^k := by
    have h := power d
    change (d+1)*4^k ≤ 5^k at h
    rw [Nat.add_mul,one_mul] at h
    have pos : 0 < 4^k := by positivity
    omega
  obtain ⟨B,h⟩ := sieve_count E blocks k
  refine ⟨d*B,?_⟩
  intro x large
  apply Nat.le_of_mul_le_mul_left (c:=5^k) _ (by positivity)
  calc
    5^k*(d*(((Finset.range x).filter (fun n => E n)).card)) = d*(5^k*(((Finset.range x).filter (fun n => E n)).card)) := by ring
    _ ≤ d*(4^k*x+B) := Nat.mul_le_mul_left d (h x)
    _ ≤ (d*4^k+1)*x := by rw [Nat.mul_add,Nat.add_mul,one_mul,mul_assoc]; omega
    _ ≤ _ := Nat.mul_le_mul_right x gap

/-- The exceptional set in A373634 has natural density zero. Here the
numerator counts exceptions in [0,x). -/
theorem exceptions_density_zero : Filter.Tendsto
    (fun x : ℕ => ((((Finset.range x).filter (fun n => E n)).card) : ℝ)/(x : ℝ)) Filter.atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε pos
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  have threshold : 1 < (d : ℝ)*ε := (div_lt_iff₀ pos).mp hd
  obtain ⟨N,h⟩ := exception_fraction E blocks d
  refine ⟨max N 1,?_⟩
  intro x hx
  have positive : 0 < x := (le_max_right ..).trans hx
  have xreal : (0 : ℝ) < x := by exact_mod_cast positive
  have dreal : (0 : ℝ) < d := (lt_trans (one_div_pos.mpr pos) hd)
  have limBound : (d : ℝ)*(((Finset.range x).filter (fun n => E n)).card) ≤ x := by
    exact_mod_cast h x ((le_max_left ..).trans hx)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ xreal).mpr
  apply lt_of_mul_lt_mul_left (a:=(d : ℝ)) _ dreal.le
  calc
    (d : ℝ)*(((Finset.range x).filter (fun n => E n)).card) ≤ x := limBound
    _ < ((d : ℝ)*ε)*x := by simpa using mul_lt_mul_of_pos_right threshold xreal
    _ = _ := by ring

end PracticalPolygonal

namespace PracticalPolygonal


/-- A nonconstant quadratic attains at least two fifths of the residues
at every prime large enough that its leading coefficient is invertible. -/
theorem quadratic_images (A B : ℕ) (lead : 0<A) (le : B≤A)
    (p : ℕ) (prime : p.Prime) (large : max 5 (A+1) ≤ p) :
    ∃ good : Finset (ZMod p), 2*p ≤ 5*good.card ∧
      ∀ v ∈ good, ∃ u : ℕ, ((u*(A*u-B):ℕ):ZMod p)=v := by
  let : Fact p.Prime := ⟨prime⟩
  classical
  let I := Fin ((p-1)/2)
  let j (i : I) := i.val+1
  let root (z : ZMod p) := (B+z)/(2*A)
  let f (r : ZMod p) := r*(A*r-B)
  let value (i : I) := f (root (j i : ZMod p))
  have unit (x : ℕ) (pos : 0 < x) (small : x < p) : (x : ZMod p) ≠ 0 :=
    fun h => small.not_ge (Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff ..).mp h))
  have two : (2 : ZMod p) ≠ 0 := unit 2 (by decide) (by omega)
  have aunit : (A:ZMod p) ≠ 0 := unit A lead (by omega)
  have denom : 2*(A:ZMod p) ≠ 0 := mul_ne_zero two aunit
  have jpos (i : I) : 0 < j i := Nat.succ_pos _
  have jb (i : I) : 2*j i < p := by
    have := i.isLt; dsimp [j]; omega
  have key (z : ZMod p) : (4*A)*f (root z)=z^2-(B:ZMod p)^2 := by
    dsimp [f,root]; field_simp; ring
  have inj : Function.Injective value := by
    intro i k eq
    have e := congrArg (fun t : ZMod p => (4*A)*t) eq
    change (4*A)*f (root (j i : ZMod p))=(4*A)*f (root (j k : ZMod p)) at e
    rw [key,key] at e
    have square := sub_left_inj.mp e
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp square) with same | opp
    · have hi := jb i
      have hk := jb k
      have modEq := (ZMod.natCast_eq_natCast_iff ..).mp same
      change j i % p = j k % p at modEq
      rw [Nat.mod_eq_of_lt (by omega : j i < p),Nat.mod_eq_of_lt (by omega : j k < p)] at modEq
      apply Fin.ext
      exact Nat.add_right_cancel modEq
    · have E : ((j i+j k : ℕ) : ZMod p)=0 := by push_cast; rw [opp,neg_add_cancel]
      exact (unit _ (by have := jpos i; omega) (by have := jb i; have := jb k; omega) E).elim
  let good := Finset.univ.map (⟨value,inj⟩ : I ↪ ZMod p)
  have card : good.card=(p-1)/2 := by simp [good,I]
  refine ⟨good,?_,?_⟩
  · rw [card]
    have pp : p.Prime := Fact.out
    obtain ⟨k,eq⟩ := pp.odd_of_ne_two (by omega)
    omega
  · intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    refine ⟨(root (j i : ZMod p)).val,?_⟩
    rw [cast_polynomial A B le,ZMod.natCast_zmod_val]
    rfl

end PracticalPolygonal

namespace PracticalPolygonal
open OMA.S_oeis_a373634

theorem practical_three (a : ℕ) : IsPractical (2*3^a) := by
  induction a with
  | zero => simpa using (practical_two_pow 1)
  | succ a ih =>
    rw [pow_succ,←Nat.mul_assoc]
    apply practical_mul ih (by decide)
    have h : 2 ≤ 2*3^a := Nat.le_mul_of_pos_right _ (by positivity)
    have H := Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self _ ih.1.ne')
    omega


theorem ternary_parity_root (t a n : ℕ) : ∃ u : ℕ,
    u*((6*t+3)*u-(6*t+2)) ≡ n [MOD 2*3^a] := by
  let A := 6*t+3
  let B := 6*t+2
  have le : B≤A := by dsimp [A,B]; omega
  let M := 3^a
  let : NeZero M := ⟨by dsimp [M]; positivity⟩
  let f (x : ZMod M) := x*(A*x-B)
  have inj : Function.Injective f := by
    intro x y eq
    let z : ℤ := (A:ℤ)*((x+y).val:ℤ)-B
    have cop : IsCoprime z 3 := by
      refine ⟨1,2*(t:ℤ)+1-(2*(t:ℤ)+1)*(x+y).val,?_⟩
      dsimp [z,A,B]; ring
    have unit := (ZMod.coe_int_isUnit_iff_isCoprime z M).mpr
      (show IsCoprime z (M:ℤ) by dsimp [M]; exact_mod_cast cop.pow_right (n:=a)).symm
    have cz : (z : ZMod M)=A*(x+y)-B := by dsimp [z]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [cz] at unit
    apply unit.mul_left_cancel
    dsimp [f] at eq
    linear_combination eq
  obtain ⟨x,eq⟩ := Finite.surjective_of_injective inj (n:ZMod M)
  have tern : x.val*(A*x.val-B) ≡ n [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa only [cast_polynomial A B le,ZMod.natCast_zmod_val] using eq
  have two : n*(A*n-B) ≡ n [MOD 2] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [cast_polynomial A B le]
    dsimp [A,B]
    push_cast
    exact (show ∀ v q : ZMod 2, v*((6*q+3)*v-(6*q+2))=v by decide) _ _
  obtain ⟨u,_,root⟩ := lift_congruence _ (polynomial_compatible A B le)
    2 M n x.val n (by decide) (by dsimp [M]; positivity)
    ((by decide : Nat.Coprime 2 3).pow_right a) two tern
  exact ⟨u,root⟩

end PracticalPolygonal

namespace PracticalPolygonal
open OMA.S_oeis_a373634
open Classical

/-- A congruence-preserving sequence bounded by Ck² gives density one
after addition of practical numbers if it covers every residue along
a geometric sequence of practical moduli and at least two fifths of the residues at all large primes. -/
theorem sequence_density (Q : ℕ → ℕ) (C : ℕ) (cp : 0<C) (growth : ∀ k, Q k ≤ C*k^2)
    (compatible : ∀ m u v : ℕ, u ≡ v [MOD m] → Q u ≡ Q v [MOD m])
    (b w : ℕ) (base : 1<b) (wp : 0<w) (pr_scale : ∀ a, IsPractical (w*b^a))
    (onto : ∀ a n : ℕ, ∃ u : ℕ, Q u ≡ n [MOD w*b^a])
    (K : ℕ) (images : ∀ p : ℕ, p.Prime → K ≤ p → ∃ A : Finset (ZMod p),
      2*p ≤ 5*A.card ∧ ∀ v ∈ A, ∃ u : ℕ, (Q u : ZMod p)=v)
    (E : ℕ → Prop) (cover : ∀ u y : ℕ, IsPractical y → ¬ E (y+Q u)) :
    Filter.Tendsto (fun x : ℕ => ((((Finset.range x).filter E).card : ℝ)/(x:ℝ))) Filter.atTop (nhds 0) :=
  exceptions_density_zero E (block_sieve Q C cp growth compatible b w base wp pr_scale onto K images E cover)

/-- Any quadratic u(Au−B) with a positive even leading coefficient and
an odd B ≤ A satisfies the hypotheses of the prime-block sieve. -/
theorem quadratic_density (A B : ℕ) (lead : 0<A) (le : B≤A) (evenA : Even A) (oddB : Odd B)
    (E : ℕ → Prop) (cover : ∀ u y : ℕ, IsPractical y → ¬ E (y+u*(A*u-B))) :
    Filter.Tendsto (fun x : ℕ => ((((Finset.range x).filter E).card : ℝ)/(x:ℝ))) Filter.atTop (nhds 0) := by
  apply sequence_density (fun u => u*(A*u-B)) A lead _ (polynomial_compatible A B le)
    2 1 (by decide) (by decide) (by simpa using practical_two_pow) (by simpa using root_binary A B le evenA oddB) (max 5 (A+1)) (quadratic_images A B lead le) E cover
  intro k
  calc
    k*(A*k-B) ≤ k*(A*k) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    _ = A*k^2 := by ring

/-- For every odd number of sides s ≥ 5, the integers missing from the sums
of one practical number and one ordinary s-gonal number have density zero. -/
theorem odd_polygonal_density (s : ℕ) (sides : 5 ≤ s) (odd : Odd s) :
    Filter.Tendsto (fun X : ℕ =>
      (((@Finset.filter ℕ (fun n => ¬ ∃ y k : ℕ, IsPractical y ∧
        n=y+k*((s-2)*k-(s-4))/2) (fun _ => Classical.propDecidable _) (Finset.range X)).card : ℝ)/(X:ℝ))) Filter.atTop (nhds 0) := by
  have b : Odd (s-4) := by obtain ⟨w,h⟩ := odd; exact ⟨w-2,by omega⟩
  refine quadratic_density (2*(s-2)) (s-4) (by omega) (by omega) (even_two_mul _) b
    (fun n => ¬ ∃ y k : ℕ, IsPractical y ∧ n=y+k*((s-2)*k-(s-4))/2) ?_
  intro u y pr no
  apply no
  refine ⟨y,2*u,pr,?_⟩
  rw [show (s-2)*(2*u)=(2*(s-2))*u by ring,Nat.mul_assoc 2 u,
    Nat.mul_div_cancel_left _ (by decide : 0<2)]

/-- For every s ≥ 6 congruent to 2 modulo 4, the same density statement
holds using the ordinary polygonal polynomial at all indices. -/
theorem two_mod_four_polygonal_density (s : ℕ) (sides : 6 ≤ s) (res : s%4=2) :
    Filter.Tendsto (fun X : ℕ =>
      (((@Finset.filter ℕ (fun n => ¬ ∃ y k : ℕ, IsPractical y ∧
        n=y+k*((s-2)*k-(s-4))/2) (fun _ => Classical.propDecidable _) (Finset.range X)).card : ℝ)/(X:ℝ))) Filter.atTop (nhds 0) := by
  let A := 2*(s/4)
  let B := A-1
  have a : 0<A := by dsimp [A]; omega
  have ab : B ≤ A := Nat.sub_le ..
  have b : Odd B := by refine ⟨s/4-1,?_⟩; dsimp [A,B]; omega
  refine quadratic_density A B a ab (even_two_mul _) b
    (fun n => ¬ ∃ y k : ℕ, IsPractical y ∧ n=y+k*((s-2)*k-(s-4))/2) ?_
  intro u y pr no
  apply no
  refine ⟨y,u,pr,?_⟩
  have hA : s-2=2*A := by dsimp [A]; omega
  have hB : s-4=2*B := by dsimp [A,B]; omega
  have twice : u*((s-2)*u-(s-4))=2*(u*(A*u-B)) := by
    rw [hA,hB,show (2*A)*u=2*(A*u) by ring,←Nat.mul_sub]
    ring
  rw [twice,Nat.mul_div_cancel_left _ (by decide : 0<2)]


/-- If s is 8 modulo 12 the natural polygonal polynomial permutes the
residues modulo 2 and modulo every power of 3. The practical moduli
2·3ᵃ thus supply the third family of density-zero exceptional sets. -/
theorem eight_mod_twelve_density (s : ℕ) (res : s%12=8) :
    Filter.Tendsto (fun X : ℕ =>
      (((@Finset.filter ℕ (fun n => ¬ ∃ y k : ℕ, IsPractical y ∧
        n=y+k*((s-2)*k-(s-4))/2) (fun _ => Classical.propDecidable _) (Finset.range X)).card : ℝ)/(X:ℝ))) Filter.atTop (nhds 0) := by
  let t := s/12
  let A := 6*t+3
  let B := 6*t+2
  have le : B≤A := by dsimp [A,B]; omega
  have ap : 0<A := by dsimp [A]; omega
  refine sequence_density (fun u => u*(A*u-B)) A ap ?_ (polynomial_compatible A B le)
    3 2 (by decide) (by decide) practical_three (ternary_parity_root t)
    (max 5 (A+1)) (quadratic_images A B ap le) _ ?_
  · intro k
    calc
      k*(A*k-B) ≤ k*(A*k) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
      _ = A*k^2 := by ring
  · intro u y pr no
    apply no
    refine ⟨y,u,pr,?_⟩
    have a : s-2=2*A := by dsimp [A,t]; omega
    have b : s-4=2*B := by dsimp [B,t]; omega
    have h : u*((s-2)*u-(s-4))=2*(u*(A*u-B)) := by
      rw [a,b,show (2*A)*u=2*(A*u) by ring,←Nat.mul_sub]; ring
    rw [h,Nat.mul_div_cancel_left _ (by decide : 0<2)]

end PracticalPolygonal

namespace PracticalPolygonal
open OMA.S_oeis_a373634

/-- Somu and Tran, Lemma 11. Without a divisor 3 or 4 the two divisors
1 and 2 alone cannot express 4 as a sum of distinct divisors. -/
theorem small_practical {y : ℕ} (pr : IsPractical y) (three : ¬3 ∣ y) (four : ¬4 ∣ y) :
    y=1 ∨ y=2 := by
  by_contra bad
  have yl : 4 ≤ y := by have := pr.1; omega
  obtain ⟨D,ds,total⟩ := pr.2 4 yl
  have subset : D ⊆ ({1,2} : Finset ℕ) := by
    intro d hd
    have divides := Nat.dvd_of_mem_divisors (ds hd)
    have pos := Nat.pos_of_mem_divisors (ds hd)
    have bound := Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hd
    rw [total] at bound
    have ne3 : d≠3 := by rintro rfl; exact three divides
    have ne4 : d≠4 := by rintro rfl; exact four divides
    simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have h := Finset.sum_le_sum_of_subset (f:=fun d : ℕ => d) subset
  rw [total,show (∑ d ∈ ({1,2}:Finset ℕ),d)=3 by decide] at h
  omega

/-- When s is 0 or 4 modulo 12 there is a residue modulo 12 missed by
the polygonal polynomial both modulo 3 and modulo 4. In that residue,
a representation necessarily uses 1 or 2 as its practical summand. -/
theorem obstruction_residue (s : ℕ) (sides : 4 ≤ s) (cl : s%12=0 ∨ s%12=4) :
    ∃ r < 12, ∀ n y k : ℕ, n%12=r → IsPractical y →
      n=y+k*((s-2)*k-(s-4))/2 → y=1 ∨ y=2 := by
  let t := s/4
  let A := 2*t-1
  let B := 2*t-2
  have tp : 1≤t := by dsimp [t]; omega
  have param : s=4*t := by dsimp [t]; omega
  have m3 : t%3≠2 := by omega
  have le : B≤A := by dsimp [A,B]; omega
  have castA : (A:ZMod 12)=2*(t:ZMod 12)-1 := by
    dsimp [A]; push_cast [Nat.cast_sub (by omega : 1≤2*t)]; rfl
  have castB : (B:ZMod 12)=2*(t:ZMod 12)-2 := by
    dsimp [B]; push_cast [Nat.cast_sub (by omega : 2≤2*t)]; rfl
  have formula (k : ℕ) : k*((s-2)*k-(s-4))/2=k*(A*k-B) := by
    have a : s-2=2*A := by dsimp [A]; omega
    have b : s-4=2*B := by dsimp [B]; omega
    have twist : k*((s-2)*k-(s-4))=2*(k*(A*k-B)) := by
      rw [a,b,show (2*A)*k=2*(A*k) by ring,←Nat.mul_sub]; ring
    rw [twist,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  have lookup : ∀ z : ZMod 12, z.val%3≠2 → ∃ r : Fin 12, ∀ u : ZMod 12,
      let q := (u*((2*z-1)*u-(2*z-2))).val
      q%3≠r.val%3 ∧ q%4≠r.val%4 := by decide +kernel
  have tz : (t:ZMod 12).val%3≠2 := by
    rwa [ZMod.val_natCast,Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 12)]
  obtain ⟨r,denied⟩ := lookup (t:ZMod 12) tz
  refine ⟨r.val,r.isLt,?_⟩
  intro n y k residue practical eq
  rw [formula] at eq
  have obs := denied (k:ZMod 12)
  have canon : (k*((2*(t:ZMod 12)-1)*k-(2*t-2)):ZMod 12).val=(k*(A*k-B))%12 := by
    rw [←castA,←castB,←cast_polynomial A B le,ZMod.val_natCast]
  dsimp only at obs
  rw [canon,Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 12),Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 12)] at obs
  have n3 : n%3=r.val%3 := by rw [←residue,Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 12)]
  have n4 : n%4=r.val%4 := by rw [←residue,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 12)]
  apply small_practical practical <;> omega

end PracticalPolygonal

namespace PracticalPolygonal
open OMA.S_oeis_a373634
open Classical

theorem polygonal_ge_square (s k : ℕ) (sides : 4 ≤ s) :
    k^2 ≤ k*((s-2)*k-(s-4))/2 := by
  cases k with
  | zero => simp
  | succ k =>
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le sides
    rw [hj]
    have aa : 4+j-2=j+2 := by omega
    have bb : 4+j-4=j := by omega
    rw [aa,bb,show (j+2)*(k+1)=j*k+2*(k+1)+j by ring,Nat.add_sub_cancel]
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    nlinarith only [Nat.zero_le ((k+1)*(j*k))]

/-- On a square-length block, an entire congruence class modulo 12 is
exceptional apart from at most 8t translates of ordinary polygonal numbers. -/
theorem obstruction_count (s : ℕ) (sides : 4 ≤ s) (cl : s%12=0 ∨ s%12=4) (t : ℕ) :
    t^2 ≤ (@Finset.filter ℕ (fun n => ¬ ∃ y k : ℕ, IsPractical y ∧
      n=y+k*((s-2)*k-(s-4))/2) (fun _ => Classical.propDecidable _)
      (Finset.range (12*t^2))).card+8*t := by
  classical
  let P := fun k : ℕ => k*((s-2)*k-(s-4))/2
  let E := fun n : ℕ => ¬ ∃ y k : ℕ, IsPractical y ∧ n=y+P k
  let : DecidablePred E := fun _ => Classical.propDecidable _
  let F := @Finset.filter ℕ E (fun _ => Classical.propDecidable _) (Finset.range (12*t^2))
  change t^2 ≤ F.card+8*t
  obtain ⟨r,small,only⟩ := obstruction_residue s sides cl
  let R := (Finset.range (t^2)).image (fun q => 12*q+r)
  let U (j : ℕ) := (Finset.range (4*t)).image (fun k => j+P k)
  have num : R.card=t^2 := by
    dsimp [R]; rw [Finset.card_image_of_injective _ (by intro x y eq; dsimp at eq; omega),Finset.card_range]
  have sub : R ⊆ F ∪ (U 1 ∪ U 2) := by
    intro n hn
    obtain ⟨q,mem,rfl⟩ := Finset.mem_image.mp hn
    have ltq := Finset.mem_range.mp mem
    have size : 12*q+r < 12*t^2 := by omega
    by_cases exc : E (12*q+r)
    · exact Finset.mem_union_left _ (by change _ ∈ Finset.filter E _; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr size,exc⟩)
    · change ¬ ¬ ∃ y k : ℕ, IsPractical y ∧ 12*q+r=y+P k at exc
      replace exc := Classical.not_not.mp exc
      obtain ⟨y,k,pr,eq⟩ := exc
      have res : (12*q+r)%12=r := by omega
      have bound := polygonal_ge_square s k sides
      change k^2 ≤ P k at bound
      have short : k < 4*t := by
        by_contra! h
        have sq := Nat.pow_le_pow_left h 2
        nlinarith only [sq,bound,size,eq,Nat.zero_le y]
      have hx : 12*q+r ∈ U y := Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr short,eq.symm⟩
      rcases only (12*q+r) y k res pr eq with rfl|rfl
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hx)
  have lim (j : ℕ) : (U j).card ≤ 4*t :=
    (Finset.card_image_le).trans_eq (Finset.card_range _)
  have a := Finset.card_le_card sub
  have b := Finset.card_union_le F (U 1 ∪ U 2)
  have c := Finset.card_union_le (U 1) (U 2)
  have l1 := lim 1
  have l2 := lim 2
  omega

/-- The obstruction has positive lower density along X=12t², so the
exceptional fraction cannot converge to zero. -/
theorem obstruction_not_zero (s : ℕ) (sides : 4 ≤ s) (cl : s%12=0 ∨ s%12=4) :
    ¬ Filter.Tendsto (fun X : ℕ =>
      (((@Finset.filter ℕ (fun n => ¬ ∃ y k : ℕ, IsPractical y ∧
        n=y+k*((s-2)*k-(s-4))/2) (fun _ => Classical.propDecidable _) (Finset.range X)).card : ℝ)/(X:ℝ))) Filter.atTop (nhds 0) := by
  intro zero
  obtain ⟨N,small⟩ := Metric.tendsto_atTop.mp zero (1/25) (by norm_num)
  let t := N+16
  let X := 12*t^2
  have ht : 16 ≤ t := by dsimp [t]; omega
  have hX : N ≤ X := by dsimp [t,X]; nlinarith
  have pos : (0:ℝ) < X := by exact_mod_cast (show 0<X by dsimp [X]; positivity)
  have h := small X hX
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at h
  have up := (div_lt_iff₀ pos).mp h
  have lo := obstruction_count s sides cl t
  let D := (@Finset.filter ℕ (fun n => ¬ ∃ y k : ℕ, IsPractical y ∧
        n=y+k*((s-2)*k-(s-4))/2) (fun _ => Classical.propDecidable _) (Finset.range X)).card
  change t^2 ≤ D+8*t at lo
  change (D:ℝ)<1/25*X at up
  have lower : X ≤ 24*D := by dsimp [X]; nlinarith only [lo,Nat.mul_le_mul_right t ht]
  have hlow : (X:ℝ) ≤ 24*(D:ℝ) := by exact_mod_cast lower
  linarith

end PracticalPolygonal

namespace PracticalPolygonal
open OMA.S_oeis_a373634
open Classical

/-- For s ≥ 4 the ordinary s-gonal numbers, added to the practical
numbers, have density one precisely in ten of the twelve classes of s. -/
theorem density_classification (s : ℕ) (sides : 4 ≤ s) :
    Filter.Tendsto (fun X : ℕ =>
      (((@Finset.filter ℕ (fun n => ¬ ∃ y k : ℕ, IsPractical y ∧
        n=y+k*((s-2)*k-(s-4))/2) (fun _ => Classical.propDecidable _) (Finset.range X)).card : ℝ)/(X:ℝ))) Filter.atTop (nhds 0)
      ↔ s%12≠0 ∧ s%12≠4 := by
  constructor
  · intro limit
    exact ⟨fun h => obstruction_not_zero s sides (Or.inl h) limit,
      fun h => obstruction_not_zero s sides (Or.inr h) limit⟩
  · rintro ⟨h₀,h₄⟩
    by_cases odd : s%2=1
    · exact odd_polygonal_density s (by omega) (Nat.odd_iff.mpr odd)
    by_cases two : s%4=2
    · exact two_mod_four_polygonal_density s (by omega) two
    exact eight_mod_twelve_density s (by omega)

end PracticalPolygonal

namespace PracticalPolygonal
open OMA.S_oeis_a373634

theorem seventeen_even (x : ℕ) : polygonal (2*x)=x*(30*x-13) := by
  unfold polygonal
  rw [show 15*(2*x)=30*x by ring,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2)]

/-- Solving a linear congruence modulo d forces the 17-gonal congruence
modulo d² whenever d² divides the discriminant. -/
theorem lift_square (n d x : ℕ) (cop : Nat.Coprime 120 d) (root : 60*x ≡ 13 [MOD d])
    (disc : d^2 ∣ 120*n+169) : x*(30*x-13) ≡ n [MOD d^2] := by
  obtain ⟨c,hc⟩ := Nat.modEq_iff_dvd.mp root
  push_cast at hc
  have multiple : ((d^2:ℕ):ℤ) ∣ (60*(x:ℤ)-13)^2 := by
    refine ⟨c^2,?_⟩
    push_cast
    rw [show 60*(x:ℤ)-13= -((d:ℤ)*c) by linarith]
    ring
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr multiple
  push_cast at zero
  have other := (ZMod.natCast_eq_zero_iff ..).mpr disc
  push_cast at other
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_polynomial 30 13 (by decide)]
  let unit := ZMod.unitOfCoprime 120 (cop.pow_right 2)
  apply unit.isUnit.mul_left_cancel
  change (120:ZMod (d^2))*(x*(30*x-13))=120*n
  linear_combination zero - other

/-- With a square divisor d² of 120n+169 one only needs to search d
positions for the odd congruence, while the practical summand gains d². -/
theorem square_divisor_tail (n d e : ℕ) (large_d : 11 ≤ d) (cop : Nat.Coprime 120 d)
    (seed : d ≤ 2*2^e) (large : 30*d^2*4^e ≤ n) (disc : d^2 ∣ 120*n+169) :
    IsRepresentable n := by
  have dp : 0<d := by omega
  have block : 0<30*d^2 := by positivity
  let a := Nat.log 4 (n/(30*d^2))
  have minpow : 4^e ≤ n/(30*d^2) := (Nat.le_div_iff_mul_le block).mpr (by simpa only [mul_comm] using large)
  have ea : e ≤ a := Nat.le_log_of_pow_le (by decide) minpow
  have qp : 0<n/(30*d^2) := (by positivity : 0<4^e).trans_le minpow
  have low := (Nat.le_div_iff_mul_le block).mp (Nat.pow_log_le_self 4 qp.ne')
  have high := (Nat.div_lt_iff_lt_mul block).mp (Nat.lt_pow_succ_log_self (by decide : 1<4) (n/(30*d^2)))
  let t := 2^a
  have tp : 0<t := by dsimp [t]; positivity
  have shape : 4^a=t^2 := by dsimp [t]; rw [←pow_mul,Nat.mul_comm a 2,pow_mul]; rfl
  change 4^a*(30*d^2) ≤ n at low
  change n < 4^(a+1)*(30*d^2) at high
  rw [shape] at low
  rw [pow_succ,shape] at high
  have ct : t.Coprime d := (Nat.Coprime.of_dvd_left (by decide : 2 ∣ 120) cop).pow_left a
  let : NeZero d := ⟨dp.ne'⟩
  let inv := ZMod.unitOfCoprime 60 (Nat.Coprime.of_dvd_left (by decide : 60 ∣ 120) cop)
  let v := (↑inv⁻¹*13 : ZMod d).val
  have vr : 60*v ≡ 13 [MOD d] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    dsimp only [v]; push_cast; rw [ZMod.natCast_zmod_val]
    change (inv:ZMod d)*(↑inv⁻¹*13)=13
    rw [←mul_assoc,Units.mul_inv,one_mul]
  obtain ⟨u,hit⟩ := root_binary 30 13 (by decide) (by decide) (by decide) a n
  let x := (Nat.chineseRemainder ct u v).val
  have short : x<t*d := Nat.chineseRemainder_lt_mul ct u v tp.ne' dp.ne'
  have binary := (polynomial_compatible 30 13 (by decide) t x u (Nat.chineseRemainder ct u v).property.1).trans hit
  have lin := ((Nat.chineseRemainder ct u v).property.2.mul_left 60).trans vr
  have square := lift_square n d x cop lin disc
  let m := t*d^2
  have mp : 0 < m := by dsimp [m]; positivity
  have together : x*(30*x-13) ≡ n [MOD m] := (Nat.modEq_and_modEq_iff_modEq_mul (ct.pow_right 2)).mp ⟨binary,square⟩
  have qlt : x*(30*x-13)<n := by
    have z := Nat.pow_lt_pow_left short (by decide : 2≠0)
    have w := Nat.mul_le_mul_left x (Nat.sub_le (30*x) 13)
    nlinarith only [z,w,low]
  obtain ⟨y,eq⟩ := (Nat.modEq_iff_dvd' qlt.le).mp together
  have E : m*y+x*(30*x-13)=n := by omega
  have yp : 0<y := by cases y with
                        | zero => exact (qlt.ne (by simpa using E)).elim
                        | succ y => exact Nat.succ_pos _
  have sig : (∑ i ∈ t.divisors,i)+1=2*t := by
    dsimp [t]; rw [Nat.sum_divisors_prime_pow Nat.prime_two,Nat.geomSum_eq (by decide),pow_succ]
    have powpos : 0<2^a := by positivity
    simp only [Nat.reduceSub,Nat.div_one]; omega
  have base := practical_two_pow a
  have first : IsPractical (t*d) := practical_mul base dp (by rw [sig]; exact seed.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) ea)))
  have self (k : ℕ) (kp : 0<k) : k ≤ ∑ i ∈ k.divisors,i :=
    Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ kp.ne')
  have next := practical_mul first dp (show d ≤ (∑ i ∈ (t*d).divisors,i)+1 by
    have a := self (t*d) first.1
    have b := Nat.le_mul_of_pos_left d tp
    omega)
  have pr : IsPractical m := by simpa only [m,pow_two,Nat.mul_assoc] using next
  have big : 120 ≤ d^2 := by nlinarith only [Nat.pow_le_pow_left large_d 2]
  have lim : n ≤ m*m := by
    have prod := Nat.mul_le_mul_left (t^2*d^2) big
    dsimp [m]; nlinarith only [prod,high]
  have bound : y ≤ m := Nat.le_of_mul_le_mul_left (by nlinarith only [E,lim,Nat.zero_le (x*(30*x-13))]) mp
  exact ⟨m*y,2*x,practical_mul pr yp (by have := self m mp; omega),by rw [seventeen_even]; exact E⟩

end PracticalPolygonal

namespace PracticalPolygonal
open OMA.S_oeis_a373634
open Classical

/-- Every square divisor in the entire moving range
11 ≤ d ≤ (n/30)^(1/4) forces a practical-plus-17-gonal representation.
Coprimality with 120 holds automatically for divisors of 120n+169. -/
theorem square_range (n d : ℕ) (hd : 11 ≤ d) (size : 30*d^4 ≤ n)
    (disc : d^2 ∣ 120*n+169) : IsRepresentable n := by
  have dp : 0<d := by omega
  have all : Nat.Coprime 120 (120*n+169) := by
    rw [Nat.add_comm,Nat.coprime_add_mul_left_right]; decide
  have cop := Nat.Coprime.of_dvd_right ((show d ∣ d^2 by rw [pow_two]; exact dvd_mul_right ..).trans disc) all
  let e := Nat.log 2 d
  have below : 2^e ≤ d := Nat.pow_log_le_self _ dp.ne'
  have above := Nat.lt_pow_succ_log_self (by decide : 1<2) d
  change d < 2^(e+1) at above
  rw [pow_succ] at above
  apply square_divisor_tail n d e hd cop (by omega) _ disc
  have shape : 4^e=(2^e)^2 := by rw [←pow_mul,Nat.mul_comm e 2,pow_mul]; rfl
  rw [shape]
  exact (Nat.mul_le_mul_left (30*d^2) (Nat.pow_le_pow_left below 2)).trans (by nlinarith only [size])

/-- The catalog's full set of unrepresented integers has natural density zero. -/
theorem seventeen_density : Filter.Tendsto (fun X : ℕ =>
    (((@Finset.filter ℕ (fun n => ¬ IsRepresentable n) (fun _ => Classical.propDecidable _) (Finset.range X)).card : ℝ)/(X:ℝ))) Filter.atTop (nhds 0) := by
  apply quadratic_density 30 13 (by decide) (by decide) (by decide) (by decide)
    (fun n => ¬ IsRepresentable n)
  intro k y pr no
  exact no ⟨y,2*k,pr,by rw [seventeen_even]⟩

end PracticalPolygonal

namespace PracticalPolygonal
open OMA.S_oeis_a373634

/-- The 36 divisor-gap witnesses for 9314 are due to @shakayami,
https://github.com/lefttosolve2/open-math-agents/pull/99503 .
A missing subsum among the divisors at most w obstructs practicality. -/
theorem endpoint_9314 : ¬ IsRepresentable 9314 := by
  rintro ⟨p,k,pr,eq⟩
  unfold polygonal at eq
  have short : k<36 := by
    by_contra! large
    have bound : 36*(15*36-13) ≤ k*(15*k-13) := Nat.mul_le_mul large (by omega)
    omega
  let witnesses : List ℕ := [4,2,2,4,43,2,2,64,13,2,2,121,16,2,2,8,4,2,
    2,4,92,2,2,61,4,2,2,4,64,2,2,8,13,2,2,13]
  have table : ∀ i : Fin 36,
      let z := 9314-polygonal i.val
      let w := witnesses[i.val]?.getD 0
      w ≤ z ∧ (∑ e ∈ (Finset.range (w+1)).filter (fun e => e ∣ z),e)<w := by
    decide +kernel
  let w := witnesses[k]?.getD 0
  have row := table ⟨k,short⟩
  have yp : 9314-polygonal k=p := by unfold polygonal; omega
  change w ≤ 9314-polygonal k ∧ (∑ e ∈ (Finset.range (w+1)).filter (fun e => e ∣ 9314-polygonal k),e)<w at row
  rw [yp] at row
  obtain ⟨D,ds,total⟩ := pr.2 w row.1
  have sub : D ⊆ (Finset.range (w+1)).filter (fun e => e ∣ p) := by
    intro e mem
    have le := Finset.single_le_sum (f:=fun j : ℕ => j) (fun _ _ => Nat.zero_le _) mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.dvd_of_mem_divisors (ds mem)⟩
  have upper := Finset.sum_le_sum_of_subset (f:=fun j : ℕ => j) sub
  omega

end PracticalPolygonal

namespace PracticalPolygonal
open OMA.S_oeis_a373634

/-- Each digit chooses a multiplier from 1 to the current practical
number plus one. Thus every decoded prefix is practical, regardless of
the digits supplied by the certificate. -/
theorem prefix_practical (steps : List ℕ) (v c : ℕ) (pr : IsPractical v) :
    IsPractical ((steps.foldl (fun (z : ℕ × ℕ) _ =>
      (z.1*(z.2%(z.1+1)+1),z.2/(z.1+1))) (v,c)).1) := by
  induction steps generalizing v c with
  | nil => exact pr
  | cons _ tail ih =>
    apply ih
    apply practical_mul pr (by omega)
    have self := Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ pr.1.ne')
    have h := Nat.mod_lt c (Nat.succ_pos v)
    change c%(v+1)+1 ≤ _
    exact Nat.add_le_add_right ((show c%(v+1) ≤ v from Nat.le_of_lt_succ h).trans self) 1

theorem six_abundant (v : ℕ) (vp : 0<v) (six : 6 ∣ v) : 2*v ≤ ∑ d ∈ v.divisors,d := by
  obtain ⟨k,rfl⟩ := six
  rw [Nat.mul_comm 6 k] at *
  have kp : 0<k := by omega
  have h := sigma_mul_lower k 6 kp (by decide)
  rw [show (∑ i ∈ Nat.divisors 6,i)=12 by decide] at h
  omega

/-- Check consecutive points of a progression. Each fixed-width word
stores a 17-gonal index in its low ten bits and seven mixed-radix
digits describing a practical divisor in its remaining bits. -/
theorem certified_run (lo step count width : ℕ) (words : List ℕ)
    (ok : (List.range count).all (fun i =>
      let word := ((words[i/64]?.getD 0) >>> (width*(i%64))) % (2^width)
      let k := word%1024
      let b := ((List.range 7).foldl (fun (z : ℕ × ℕ) _ =>
        (z.1*(z.2%(z.1+1)+1),z.2/(z.1+1))) (1,word/1024)).1
      let n := lo+step*i
      let y := n-polygonal k
      decide (polygonal k<n ∧ b ∣ y ∧ y/b≤(if 6 ∣ b then 2*b else b)+1)) = true)
    (i : ℕ) (bound : i<count) : IsRepresentable (lo+step*i) := by
  have hi := of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr bound))
  let word := ((words[i/64]?.getD 0) >>> (width*(i%64))) % (2^width)
  let k := word%1024
  let b := ((List.range 7).foldl (fun (z : ℕ × ℕ) _ =>
    (z.1*(z.2%(z.1+1)+1),z.2/(z.1+1))) (1,word/1024)).1
  let n := lo+step*i
  let y := n-polygonal k
  change polygonal k<n ∧ b ∣ y ∧ y/b≤(if 6 ∣ b then 2*b else b)+1 at hi
  obtain ⟨less,divides,small⟩ := hi
  have bp : IsPractical b := prefix_practical (List.range 7) 1 (word/1024) practical_one
  have pos : 0<y := Nat.sub_pos_of_lt less
  have ratio := Nat.div_pos (Nat.le_of_dvd pos divides) bp.1
  have enough : y/b ≤ (∑ i ∈ b.divisors,i)+1 := by
    split at small
    · have := six_abundant b bp.1 (by assumption); omega
    · have := Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ bp.1.ne'); omega
  have pr := practical_mul bp ratio enough
  rw [Nat.mul_div_cancel' divides] at pr
  exact ⟨y,k,pr,Nat.sub_add_cancel less.le⟩

end PracticalPolygonal

namespace PracticalPolygonal
open OMA.S_oeis_a373634

private theorem finite_11_0 (i : ℕ) (bound : i < 512) : IsRepresentable (9365+121*i) := by
  apply certified_run 9365 121 512 30 [
    0x30c000984250008709003374050251104c008840900221020000742e0021503c008241a00d2905c0458402000290b00033c0500119060008dc21048ed06c0003c2d002b10200033c09000cf02000854020047d07c002e41e0010d0500060c260047d03000b2405000030ac064bc0e01341050004940d001c109000434020066301000984120047d08001a840a00119000003141d001250100033c160014709000c140d0001d09c005dc050069f01c033740600183000008840a0013b09000044260030501001a8412000c305c0004425000c300c007ec060009305000434150069f0200073419002b100001b540a,
    0x119030033741a0134101c0031436001830ac0082422002b10c00046405001250d00337412000c508000f140d049fb00000c7402006a104001a841e01f910bc04a4c16001250c00031426003c501000434210031108c012e4090020903000314110192f090004641e000b90b00024c35002bd06c00824050031d0700000c35018ab050005dc0a000b909001a7c050017701c01a7c120030505c00ac422000c50000060c0900183020012e4160021502c0873c010023704c0004432001470bc0085406000930a00046422000c500c026ac02000c507c033b4150013b0bc00d5c1900cdd030003141a000b90a0001942d,
    0x6d502c0049421001190ec012e412002090f0012d41a003b90a0008dc220021505c00b240a000001040051c19002c901c05de42d003c502c026ac010018308c0024c360047d07000f14060110704c007343a002370b0008543501e1b0801af64150023703c004ec190012509c004ec0e002bd040012e41900ced02c000243e001b500c01a84260137d000033b40600d31020008dc02000650f0000043d002090ac00824150030505000af4010017709c008541d000930c0003143900177050004ec3a04c1704c004ec0e000c30dc0031415009e70800033c1d0011900c005dc1a0177904c00b242a006a102c008842e,
    0xd310500873c0d002150c000b2426963c904006fcc1e0000012400c440d001250f0004641a001830500070445004b90c000c140100d310cc05ed40a0031101000c4421017b501c008240d002bd03c0051c45003c5040006d44500a6b040044942e001b500c004943e00209010004ec45013c10200082425018e70c000af40200cdd04000c442d0012505c00f140100125060029ac01002b1070008540900215020008dc390018302c00c7411003050a00198c12003050b00060c06002bd000029ac0900a6b020003142a00d3102c0024c410013b00c0088402001250a0007ec29002bd05000314310031d0000012c41,
    0xf8700c008244a000c313c03d5c1a001fb12c00ee4310018305c004643e0050907c005dc06013b9030034c40d001b5090041dc0e000c3130001944e0014700c04ee405011250f00060c0a00d310100003c4e0018301c00c443d0107700c003144a0b1b105c008241e001b50bc00704190021506000c4426017f1060000044d003050ec007ec09001fb0200043441000cf11c007ec320129308c005dc4600009130033b402002090d00051c0e0bdff09000314250004512c0049429018e70100024c49001fb06c004940a001b500c0b7fc020012501c123b43e0011902c0049416000cf0ec012e40d003050400046406,
    0x2b101c0033c4d0014709000884250021509c041dc0e037230700060c01002b1110006d419004c10cc008dc2a0031d0d0008240900209020046742a0020903c0000c55001fb05000c141e002bd05c006d43a000cf13004d04290011913c00ee412001cd140005dc490031103c00824020023705c00f141e001250bc00434490009313c012d4260012513000ac439001c1140008843d00d2902000c4402002b104c008244e0020905c0279c2e003050c00033c42001471400198c36001b51400873c0a001830e0004941a002bd10006fcc120013b14001454220069f03c007040e00ccf08004df4160741305c01a843d,
    0x1d170127ec2e0012506c007040e003b9070008dc25006d507c0085455002b103c0b46c0d032450ac008dc29012930e0014540a001c100c00c444d0051501c2f7fc0e000cf13c01c4432002b109c00ac40200d310a001844150050905c04b3c160096f03c0000c5a001fb0ec00af412001fb030012d43d001190f000af44a009e707c006d445000c511c007ec05002090c00046435004b501c15eb409001fb03c041dc19001fb0ac07824160018311c004944e002b105006edc160110705c005dc4a00ccf14c0678c0e00183070007ec02001830400142432002090a0097342d004c105c00ac40a001cd00c0019456,
    0x1c10901af6405012930d001ae406027f312000854010020912000ac43e019e300c012d43901923050008243d002210f000f141a00a6b03063b4c29011250e00046422001c100c0145435004b507c029ac050023709c001945e0021515c008dc3d0031d0400046436020250c00060c3e001b500c008844d012cf04c008dc260000317c000a45e02cdf0a0008544a001cd16c001945d002c90b000c7401001cd00c0051c3a0018306c0060c2e018ab05c013042e013c10300046411001c116c0441c0200125050002045d039290cc008841d003b90dc0003c5d012930500449401002b10fc00af432001b516c00c742d] _ i bound
  decide +kernel

private theorem finite_11_512 (i : ℕ) (bound : i < 512) : IsRepresentable (71317+121*i) := by
  apply certified_run 71317 121 512 30 [
    0x519c002f465010770bc007ec2a001250fc00c1402002c9040004644e017b506c034c401002370500082456011610c001454090051502004a4c310107700c00ac4590010d16c01424150192302c00b2401002c906000044650018318000ac451010770bc008540d01f4903005fc42d002150a0177a41e019e300c006d43a01f490cc00f141d000111900f7341200237030018440d002b11500031459002c910004df40201bb7020008dc050001d18c00af435006110100337442036b703c007ec59001b5090008241a00215040006d44500221170006d4190107709000c142601f490dc0024c5e006b902c00c142e,
    0x457b04c04c6401001cd00c008244d000c519001c44460375f05c004942e0107700c070bc2600d290b000c445d0000f1ac007ec15001830dc002f46a002b113000ac412019e3090004940d0137d10000b244a0012504c014542d0177902000ee422001c100c098843e00125010008545a000b91a005de40a0030515004d040502af3010008841e001fb16004c644900183130083840e003050d00198c5d002b10e0041dc190151d0f0008dc5e0008719c00b24150020917c00af40a001fb13c005dc59002bd01c0060c65003c50e048054390030503c0051c6600d31040006d4660372302c004942200cdd12003e4c51,
    0xcdd0fc008dc16002210a00dbcc0a026791000838419003c50000873c020000f1c000c7421003b914c012d416001fb02c0049462003051600639c210031d110007ec0600d31000008dc090061101c0142439002b11a00046455004c115c00ee462018ab010008dc1a002b10b00678c0e003b90c0007ec6138c43040099e4050022108c115340d020e109000c1411003110a0007ec22019e300c05fc415000c5180008dc0a0454d01000494420023701c000446d002c90fc0006c6d001830fc0049436001771ac00704190030500001424260023708000c74090031d020004645e0001d1b0041dc0e0030510c054741e,
    0x1f4901c0085442004c102c013043d001191b00142411001c116c0130406002150b00073419002c912c033b4410018312c002e472001250e005ed43902d1b0400073471000291cc0b7fc0902dff0200088422005090000033c720011919c008542a019e30900060c5a003b909c0070471002b11000b46c0102aed060083841901077090007340e02621130000a472002091ac0051c710107700c00af41a0023717c0070445001250b000c44610051506000c143e044f90700142412002091a000f14250131903000f141100509160029ac020192314c7e99c0500125120013041d0012507c007ec2e00d2903c00c7446,
    0x30505000c7422021cf0fc0337435003110d00acbc150021508c008546d00f9314c00ac44a003c516000c441e00f5706000ac45200215120004943e003111900033c6d01f9d020070bc0a002bd1bc041dc0e000cf1dc04df4490282f10c00f145201077090008246e0388107c0049469002bd0e000af446006b9030026ac26000c51c01714406000111dc0678c0e001fb07001ae405000c31cc00c142a010770bc0007476951db10c041dc0e006b91000019475002bd1100051c66000931d0083840e002c91900030c75003b9080054743d001fb08c00b2429002150ac0007475002b105c00c7449020e100c0082465,
    0x375f00000c4459038810a0007ec7a009ab02c002047d0021518c00c1456001b51f001424510030514c08184020022103000824620013b1f00838445002bd0b0007ec5d001fb0d00088405003110dc0e35409001fb1b000434760107700c01ae44a0018315000f142d021cf02c0b8ec2e0136d000007ec310018314c0873c06003b90e0041dc3a018e706000464620018317000b241e004c117004f040a00305060029ac2a013c101c00c446900f9309c0b9dc01001fb080029ac06001fb17c1020c0904083020026ac250010d1e0001147a0030513000ee42100311080041dc19002c909c008841a058010ac1af6439,
    0x220b04c09fcc0d005091ac041dc19004b50f000b2441070fd0ac0031475002370cc008540a0031d06c09884260021501c01454210119d0d0007ec720709d03c0085411002371bc01a7c690071118007c2c4e002b118c062ac110012513001424090001d20000c1446022470601c27402004b504c0049406001c10bc008546a00215000008846501341100041dc45005151a0007ec41018ab00004f041a004b51c00060c790030511005de41601bf31b000af43e001cd1f00145442001fb1500dc8c0a00509030006d4710372301c04ee41a004b511000ac4790069f1bc0142405001c11f0008845100f5703000b245e,
    0x12517000f140a002bd0cc0678c19003c501c041dc450022102c005dc82003c51b0044946e00d310ac0088406011610400b46c1e018ab1b004d044a0220b10c041dc66002c90e0041dc3a006110f001ae41a001251cc005dc8100237100026ac0d001fb1fc00f14350012519c00854090021502000ee425001191bc008544100221040007ec49001c10bc008dc65020e100c004947d002370c000ee42a0001d20c00c14760202504c0cfa429002b116004b3c51002c905c0088401002151ec008dc390522507c09fcc55038d50ec00c742e001831c00458415002151cc0082475004c10500c9140100515120003147d] _ i bound
  decide +kernel

private theorem finite_11_1024 (i : ℕ) (bound : i < 512) : IsRepresentable (133269+121*i) := by
  apply certified_run 133269 121 512 30 [
    0x1cd21c0030c86019d7010008dc4a004b505c01c342200f8721c0033c82031410200088442003b91ac041dc3a001c121c0678c450585510c008247e01e45060034c40a0129303c00af426002151fc00b2409002c90200033c81001b521c00af47a003b904000af41e001251d0008dc350013b21c04a4c020023708c008842a01e0907000ee416036b702c0279c6506df50100882c12013c105000ee4010031d1ec007040e0030519004a4c4e000b920c09ad42a025cd03000854620031d10000c143606bd908c00af431001c100c09734050031107c00ee45a002151a000af476004b515c0033c7e002370f0014545d,
    0x11250ac008840900221020004945e00215210008541a002bd1cc113e42d003111100085461001fb1d000ee46e0008722c014542a004b51ac007ec42002371cc00f147a018ab1fc007ec89000112300882c55004b506000494860131907c041dc66070f108c00b248500d2914c00c44110031d0a00060c82003110b0011f48505e9100000c4456001fb1e00678c0e0031114c0142416001c109003594150151d100012d44e0071104c00af479003110000060c810031d0dc0809425013b90f000ac45e0012515c041dc0e0031110c004647e001831cc00c747900d310c0113e41d000872200060c6e020e11400b37c12,
    0x21517c00854220002924001c341d0835101c008dc6e003b91a000b24460004b2400024c8d005091cc007ec590454d05c0085452004c100000c447d00d6502c0130439001831fc008dc2900d310f00088462057ad04009fcc52002c91100873c1602dcf010008247d001fb12000ee451002c9200008545e017b50ac062ac1d001831bc00ee41e01341080008dc4e0031106c008dc510050919000ac48a001251a0000748e045b702c026ac05004c11cc08384450112502c01304310375f03c007040e003c51fc0449406020e114000c4446001251bc00c4462017f105c018444e020e10bc0678c0e002bd1ec0dd7c02,
    0x107700c00f14290018321000c741e003b90500678c0e003111ec04d0429003c5070041dc66002c902c00f1455002bd03000704920023723000b2406019e300c00734190224703c00af405001fb1a0003148a006110e00051c92002bd03c01c34320031d22005de42101e0904001ae43100305180004ec920022119c008dc3d05c5108c041dc19003c521000af4020051510c0184475000932400838419020e100c008843e0177904c0085481002c920c00ac4760107700c045841e003c51c008384660031d05c000a49100221060007040e00d3107004db42a02cdf07c00f146d001cd090013041102af313000c4415,
    0x4b5070005dc8d0031d14c008dc5a01f9d09c00b241a00221220034c415017b50a00abb4150023711000824860001d25c00c7442044f90800678c71002bd15c00ee41a0630303c0070445001fb1ec04d043d0023711c00b243e0469b04c01424210012520c041dc19020e10900021c95010771f0000449603dcd11c0006c9605ca5060034c4260107716c00c74690469d02000af45e002150fc00af489001c116c0678c190136d1dc1299c35005150cc018441d02e830000acbc36010770bc004947600305150099d402045a10a00678c710023710c0acbc3d004c106c00af41d0131913c05de42d0454d02c0973416,
    0x2371c001424010021512c012d41d0021519c0130451004b50e00aac4690454d150008dc76019e30bc00af48d03141040008846a013c1060008543e00a6b0cc0082481002150ec013046d0061103c00c747a020e116c0142436019e300c008dc4d0031d1200c50401038d501000af48a000b9260002f49902b2f0000184402003c504c0142475001772600070419052250600738c0202b6b04000b2439010770bc008248e017790cc0458416002bd22000314960031d17003d5c26002b11ec083840e00221070008dc5e001fb19c003148e0018320c008dc46026790b001304150000f260026ac2e002c918c00c4486,
    0x25cd09c00af432f40b919c0678c3a0022105000c446a00125240000449e003110700051c9d004b520c0184476012cf0600088441006b90a000b242d018e708c004ec9d01fe500c00ee43e0011925c00ee46900209260097346d0107700c0060c8d00ccf270005dc9902aed04c007ec75003b9180007ec91002c913014894120070d02c1573416004c11b00678c45012cf07001c340601e1b040007ec960021524000824950107716c041dc450031d1a0099e45900005270008547a0050904000ee42d001fb22c1c51422020e100c00884350130b04c041dc66004b5200178f425006110fc0de9c1e0031104c00b2475,
    0x3db310c0b46c1d002372500060c89001fb2200f5dc05003b922c01ae41e002b1230012d401003b900000114a10134104c029ac250031d08001c448a002c91b004d0465019e30bc07e7406018ab0e00678c0e0061112c1c2a44d00215130177a42a0018327c265640d0262103001304590001d2801299c22019e300c004349a002371d0008547d006b91fc007ec85002b126c06fcc010031103c4fb24350020922000c7436004b51d0007ec6e002b11e0018447d03a2507c01454720051520c007349d0001127c00c4402003112200085496003c505c0184452004c1060007ec6a0177904000af409002bd020007049d] _ i bound
  decide +kernel

private theorem finite_11_1536 (i : ℕ) (bound : i < 307) : IsRepresentable (195221+121*i) := by
  apply certified_run 195221 121 307 28 [
    0xaf47700f147901454600dd7c1a00af43704d040600af4800b7fc0100c742701c341a00af48b0678c3a164ac1b004949a0142478102fc41004649401454810000ca404d043101ae484041dc0e01c34580024ca10e2042c11a740a007ec8f004947d00ee44c00b24510f6cc4704c645e041dc03007ec8d00ee4281af647201ae42c0838419007ec97113e426008544f014546907e445009fcc290033c9b01424590b8ec1c0021ca21168414014240a1654400008841d01424070aac43d097342000c445e39f6c3000ee411012d41003e4c0a06fcc3b04d0416014543000ee465,
    0xc746f008548900b24a300af42d083842f06edc5e1638c0c007340e062ac4007d240907d2408012d4250678c5b0024ca500494a00678c7100074a70142479007340300ee41d00af41c0abcc1e00af48300b2425014245404f0411034a40c083844507e741400c449a00b243300c443e005dca0034a40504df4270abcc0a0639c1b00c441a013041300704450060ca30003ca600494930dadc0a01b549000c74390dadc0700ac446007048700c7429171442b000a4a5007342f0e2040100af49001424350130437aea94422716420041dc190145457005dc9e0060c9c00ac48d,
    0xaf4340dadc56029ac0f03e4c4a00c740f1f5a402007045b008dc8200884a704b3c0d00ee41b004948600c741f0060c9505de474007eca2008dc8300c740201454280678c3a03374a7045840600734a8008dc8100f14971f45409008843b041dc3a029ac6800494a100ee443099d41e00824a400f144900704a806edc59116dc3805ed446018440b008845507e745700ee4a10b7fc040000ca900c441700c7482006d4a800b242602acca8008549901c3468002e4a6004eca800b243206edc37008dc61041dc50054740a014249009fcc4900ee43400c7481097346b00c1476,
    0xdc8c230000cae00c7400083840e008846400494a20ade43b0aac4090aac40804674150678c2400464a5012d47700204ad083840300194ad116dc2309884090060c94014248e09dc40f20e943200af41301ae47e034a41b008dc8d06edc3f014241d099e43000c44a2008842304a4c2200c449f008843200b2473029ac2905ed40000f146100af43000b243500c444c23cb45a00ee43b041dc1900c7454041dc0e01ae410099d44e002f4ab00ac4a90838403054740515eb44c1c514090184483080941a0060ca013efc1d01ae470034a40200ee44701ae40100044ab029ac21,
    0x7ec8e007045b0b7fc42041dc5000884220678c2f008849e00314af008dc9500af4532df7416013048400314aa008dca400ee45d00314a7008547900204af1659c3104efc4300c745109fcc1f00af44600c4427041dc0e0b4243f00af41506fcc2300b2491041dc2404b3c7a115341f00f142a008546800b248e041dc0300c741100c4428002e4ae00af444012d4610b9dc2700c741d1489404041dc6600ee498014242e265643c0024cae00884400088496] _ i bound
  decide +kernel

/-- Every integer above 9314 congruent to 48 modulo 121 is represented. -/
theorem class_121 (n : ℕ) (large : 9314<n) (cl : n%121=48) : IsRepresentable n := by
  by_cases tail : 232320 ≤ n
  · apply square_divisor_tail n 11 3 (by decide) (by decide) (by decide) tail
    change 121 ∣ 120*n+169
    omega
  have low : 9365 ≤ n := by omega
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' low).mp (show 9365 ≡ n [MOD 121] by change 48=n%121; exact cl.symm)
  have eq : n=9365+121*i := by omega
  have last : i < 1843 := by omega
  by_cases h1024 : i < 1024
  · by_cases h512 : i < 512
    · have h := finite_11_0 (i-0) (by omega)
      rwa [show 9365+121*(i-0)=n by omega] at h
    · have h := finite_11_512 (i-512) (by omega)
      rwa [show 71317+121*(i-512)=n by omega] at h
  · by_cases h1536 : i < 1536
    · have h := finite_11_1024 (i-1024) (by omega)
      rwa [show 133269+121*(i-1024)=n by omega] at h
    · have h := finite_11_1536 (i-1536) (by omega)
      rwa [show 195221+121*(i-1536)=n by omega] at h

private theorem finite_13_0 (i : ℕ) (bound : i < 512) : IsRepresentable (9464+169*i) := by
  apply certified_run 9464 169 512 28 [
    0xac41100c14100198c120449408004641900044330073405029ac080051c0e03e1c2c003142e0088427006d4290046413000243100c14140198c250051c17003141d0786c0000734210003c2f03ffc0a0085427002042d004641000ac41500af4170030c0d00c740307e440e003140700464120060c2700494160082427007ec16000442b0198c0900314140031401005dc27000242a0031404009841e006d4080031416011f403008841a00044280051c01012e41b00ac4010033c0400c4405006d407004ec1e00314080021c2204b3c000043402011f407011f4120024c18,
    0x64bc25002043f01a7c31014240f008dc0601c441700ac406007042c033740a0070433006d43500c441c007ec1d98b4437000743d007040c00494110786c270051c32004342c0003c3d01a640c00c441d008843401a7c15034a434004ec31005dc00004643202acc2c0021c390449423007ec0e006d418011f42900854340795c0d02b441700d5c19029ac0b0070411000003900464360795c00004ec0d0060c3400d5c1a00464040051c0500f14080031425004ec000198c1d00704280051c29008dc1b0049401004341b01b540a00c1404033742a062ac1402acc21004640f,
    0x4df426012d418004343e004641f123b43e00c44080006c4a0051c28007ec2e00c144004ee40a0019447007ec2d006d41b003143e02c3403006d42101a8438007ec420024c43007340201a7c0401c44010007447006d43100ac418007040e007ec23002e4420070420000444600c1424000244605ed42406edc2100704170033c36006d40300c742605de41300af42100434200060c4100c143c0082441003142b0031436012e40000c4401006d400005dc410073407000a442034c40b012e402004342701a7c0e000a4400046406007042f004ec3d033741800af405007ec0b,
    0x4c64020000c5400b2436006d42c00f140a0082400004ec4a007ec38007ec3e1c83c24004940d007043c00c442915eb410008544e00ac417007040a004941b00c443e00c1437033b44e014540b00ac44600c740f0060c4e00c142800c441e0051c33005dc0d0051c44012d40e001944f0046442004ec47029ac12008dc40004ec4d0000c4f004944500af444007ec45005dc2700c743500314340051c260e2040b01c44110051c0b0337411004ec4c00314450060c00013042200b2403005dc1a02b4410008dc050006c4c064bc11026ac300145411008dc0f0051c1a025bc0b,
    0x3e1c45006d453062ac0101454240073429008dc1400c4406113e417018441903e1c3c00ac42601454070051c4d00314538709c01004643c007041a0049413001145a04d040800ac449008dc1f0012c5900c140701304390abcc17008240d007ec2000ac44a000a458034c41e025bc0800494310030c5700af41d0060c000049409002045700c7416002e45400c4432009844f0051c52008dc30006d43a00c14330007456007040700c4421007043b029ac3200ac43f00af402006d44301a7c09006d42f02b441600c1403006d43e002e44f004942a00ac420008240d008dc2b,
    0xd5c5e012d41b00734560070404004942100f145300ee416008dc08003144a004941007f940600ac41400c1401004641800ac435014244c00ac45a00af408002e45e033740f02b440e00c1413003144e000a45f00044610007460004643e03e4c030c914210021c5f007ec2900114600073432014241303e1c1202b4408007ec4d014240304efc1a00c141c00c143900f143b008540d0031454004940200af410026ac39007044400af4220085400008dc0102c341b0021c5d081840c00464460060c5b006d441006d440000445d0060c0007d240101b5407004ec59005dc5b,
    0x873c0e04df43f007ec3100b2417000746a007041b004940e014541f008dc55008dc4c007ec11007043f013043200ee42807c2c1a007ec1b02c342600ee418083840e004346700af439004ec5f064bc4a007040f01ae402b3dcc04003145d007ec13054741909fcc1f007ec2a0007467007ec5e008dc3c007042e00c440c07c2c0d0c91428000a4660786c5b0117c6600734000049426008dc230051c560aac40700ac416007ec3b01304290070410029ac1103e1c5004efc0d0024c64000146501454370e2042a0060c27007ec3204efc00008241a00b241301304060441c30,
    0x12d421014545000c1416007046f012d411007ec3f004ec69002f47000c1419008240008afc020012c7000c14210279c44008840d004646c00af44a006d458012d41505de408014540100c741b00ac41d00c441f0873c1500c445304d040a00c143f0049462019ec6c430a412004ec6b0006c6e00ee433000146e00c744c018444200ee45000ee42e00af40c00c4462007342800ee42d007ec60008dc6600ac41b00c14050070464018443900af420007345e04efc00006d462113e42b02c3402004942f00b2461004940300af456002046b01c4425000446b0046455000046b] _ i bound
  decide +kernel

private theorem finite_13_512 (i : ℕ) (bound : i < 512) : IsRepresentable (95992+169*i) := by
  apply certified_run 95992 169 512 28 [
    0x8dc0e00c144801c342600ac467008dc2600af43b03e1c4902d24130060c750033c6c00ee44507c2c00007040101424480184405008dc1800af4690aac41f044943a00ac42404d04350031473080940106edc0b0060c4e0838403007046e054744c05fc405007040802c34720dc8c18008541a00b24100b8ec1200b245c09ad4150006c740c91405007ec0800f141202c340f04ee439004346f07c2c0d012d44000af41e026ac0b0abcc55012d403007343e007341f0070451014242000c144605ed413007345900c44100070466080942b04efc0d0073433007ec6a0073467,
    0x9dc41a00c7440007340600ac45f00ee422007044b01c343500ac437008dc35014243b00c445504df40b0051c6601844100882c0900b24440073461007341800ac43e008243400494720051c6f0024c7a0145454007341100af4280acbc510043474012d43a004944b003146e04db41f02b445d007ec670033c7200c443c0279c1d00ee44304f042d00c141700c440a00c14180458439006d46400f14690e354230021c793933c1b00c7402007044000ac44500af47404efc0d034c403007ec0901454040e20412003146b0046476007ec4002c341e008dc24008547500ac447,
    0x2c343d1299c0c0130455008542700c142904efc3400c14450033c7b007043100c7460007340e008dc2007c2c0d034c43b014542503e1c1800ee4110142458018442d07c2c0000ee401004947b012d42600c444f0030c7e001948002c3439008dc5300b2402029ac1404c6436116dc1b07c2c4e0070463003147d01ae404007042a00af453007ec4a0b8ec4b008541a099e42f008dc6205ed41804f040101ae41b008dc2a00ac47c0070472008dc3700af43d01c34240033c760049473054742d0dc8c0800c146a04efc2704c6405006d46701b5465012d420008540d007343c,
    0x7e440a0030c8700c440e07c2c00013042a012d46b01424760458413099e42d05474100145436004ec8300b240a00c444b080945100c44070e20469012d43b008840d004945709dc41a00ac41004df422029ac4b008dc150088400012d43500af44f03f0c2d00b248000c44160b4244000c14320046473004ec81008dc43008848204d046c00f141d01c343700ee42a008246809dc40d001948403e1c1d014247003e1c39026ac3b00854820142460026ac0200c141f054740904d041707c2c1a007045709dc41a01304430060c8200c745c00c742200ac460008dc090782423,
    0x14247104d041f04db41e06edc50008dc4d002f48c01844261c2744c005dc750cfd4200873c01007340f09dc41a00464880acbc39078240301c3419008540003ffc32149e4070142421001148c00ac4850a0bc0b06fcc3e01ae440007347e07c2c0004efc0d0051c7f0030c89008dc3b00c7439007342300af42504efc00007ec6d0073410012d47e01c4413013043101ae40300c145607f941f014540962ea4370c5043200b2484007347a012e484014245d00c1444014240a00b244b004947d0051c7b01424721b7d41400c7425007ec7001ae45900c14430e7440607c2c5b,
    0xc4409014242308afc310049487007047100ee48b09ad422008848f0070461029ac1c018443507c2c0001844210073438008540d006d487007ec5500ee488007ec52008548f0051c8600854002c6c4011c3c4070051c8507c2c2703d5c3202c340b0873c1d012d45800af43600f14170142401018444b00f143e0006c900639c2d005dc8f0033c89115ec0800f14710f6cc1c148941500af42ffe7cc16034c41800ee47d0891c28014545a0070453005dc82012d40f007344a03e1c0400c743600af42c04db40a03e1c0c00c147d00b24040009c8e1c2a423041dc0a007346c,
    0xc441904efc2703e1c9207f941c007ec860b37c0f01ae4160046484008dc8507c2c27002e4960073417007ec660033c94007344d004941f012d44206edc17007342e04efc000006c96012d41000014960e20447064bc0e004349000af465004349400ac4720cfd43b3933c0a07c2c5b00c14620678c1700c44450873c20008248200c1460008dc8a00c147f007045a002f494008840d014545700ee44a0012c9400c741e0449423014243a00ee463014546509dc43463b4c2500c746b09dc40d007340c00b246202c342f03f0c21097348f0130479007046000c746e025bc8b,
    0xb245903ffc1c00f142d03e1c8004efc0d007347b00c444d0c91407034c40900af42309dc40d014240c07c2c0d04efc340070496007341403f0c2500af47b00ee41d0049497041dc2d01454080033c9901ae4570873c3e00c1473008dc520a29c300049491116dc1405de4710678c1b04efc75013042000c148500f140f007346201c34730dd7c0900ee48c018443a007ec5c007340500c440400044990142438000049900ee46c1020c0e04f04400033c92012d42f04d045507e441b004349503f0c5b007348a04db453007ec7200ee487113e4110891c0400af45d012d42c] _ i bound
  decide +kernel

private theorem finite_13_1024 (i : ℕ) (bound : i < 512) : IsRepresentable (182520+169*i) := by
  apply certified_run 182520 169 512 28 [
    0x4efc4e00b249800734760024ca00d244020aac4570c50402004ec9b00ee40a04efc27006d49500ee41c118bc1d00b2420083842500c74240b4240607c2c27012d41e0dc8c2000734190012c9f007ec9a0073407014245100ee420008540d000149f00854410ce84101c81415113e4140051c950085400000a49e178f407007343900c7423004349d008549c007047a0e2041338fdc1a00f14440de543e09dc40005ed41204efc5b00f14090060c9c000749d008249c00b247a0333c9c07c2c1a0467433034c43a007344b01424050abcc1300ac481029ac3f00f142e01a7c78,
    0x33c9e09dc400045845a00b241c0033c9d012d40800ee45e00c440f014249200c742800b240600704770070491cec1c0c00ee43e0142494079143d00c74380051c920ce848407c2c0d01ae4580666c09007344407c2c7500c1493008dc8107c2c0000c444200c449802d2432018443f38fdc0d00044a30021ca20b8ec5304efc0d00b2460008dc7909fcc1b00c448a03f0c2c054745504efc0003e4c16007347023cb4450b37c2800c446a0073490045843a00ee40403ffc0600af43805de40107f943f007340200ee4730b46c01004948c08384010021c9f029ac6901c3404,
    0xb7fc3e00b24a308094290073447079140e007340300af47d38fdc0001844091c2a453102fc0112a8c23013041104df45c0c9144500b247400c149a0547433007eca20838407006d4a20882c14012d43d00ac49f00c743207c2c2704d042a008dc6000c445200c743304efc1a014547c00c142100b243b008540d04efc000073489008545b0873c0900044a7b4eac26012d44b1299c01007340407c2c0d00ee43b00f147600b245700c44110666c7c00b245d07c2c000021ca60088400007346509dc4340021ca507e740b09dc40d00f140c00c742900704a000c447e00af45c,
    0xdc8c15007ec9706edc220aac4080030cad03d5c140d2741500314a70051c9e1c81433289f43509dc4341299c160142480006d49d004ecab161540200c44700c9141500f148c00c7449002e4ab04efc1a000a4ac0e3547200b2483008840d00f146c006d4a1007eca400464a505de42300884a900f149300c44860dc8c13007eca6007340b008540d013040c064bc1e008545b0b91c61008dca300f1479008540000b246e00f144c007344207c2c2709dc40d04efc00008dc66045841700c7406054745f00824a9014249300114aa13efc13014245a02d2407004649d00ee43f,
    0x142479177a4300a29c2100c74ac07824550073498007344607e746c04df43604df40f007ec9200c442f00f1452116841b00b242607f944c004ecae00c44080882c2200af487293340e0145488008544e00c442c0adac2e1f45418080e41d01844071c2a4090dd7c1407c2c1a0000cb000af4621c51428014241e0ce847404efc0d115343000af41d007ec9b0458456014545309fcc7104efc0000ac4920279c040aac452014542f0033cae012d478041dc0200314ac012d499062ac1400734a600b243f00ac4aa006d4a000074ae012d41400c440100af41b002e4ad014244f,
    0x1f5a4020d244130666c1207c2c000cbb41907c2c3400464ad18c0c18006d4b100314b0008dca200c443f00c444a00f1413007048d04674030000cb5080940400b243500c444c01ae421006d4b30279c49002e4b400704a100734a30051cb20021cb3045841e18cfc1f03f0c7a05ed40304db409006d4b000af42e0073454013047a04efc3400af42d07c2c5b0882c2509dc400012d41d07c2c0000ee45100c446b007348e00c449f008544104ee43f00c74960acbc8014c842200af478014245600854341c2743900c149807c2c4100ee46f00494aa04efc3400c44ae00494a7,
    0x2d241d07c2c2700b245e04efc0000ee40204db458008dc9a00b242f00f1422014540309734b6006d4ac00f14b100af48300c442501ae48401844110e744430e3540601c3417041dc1601c346000c740e004ecb814c8439012d45300f148e0873c33012d42900f148b00ac4a50006cb800ee491004ecb700af43e013047c00af48107e7450014243d00ee457014540200af44003ffc2104c648c007344900af40300824b600f144f1f5a44201ae49b00734b501c345700c44aa04efc34013041e1c2a4170051cae00b24a804efc411c2744f00c442101ae4800458432012d46f,
    0x8dcae00854000c914260ade41f07c2c0d008546816fbc0a0dc8c1b008841a00b24a000074bd012d48c04efc0d00c747b00c442600734940b9dc150dd7c470678c1104efc000891c560729c1f1f5a415013047700c740a00c441807c2c82013044f03f0c660184498008840d007345723f241119fbc0c01ae41e01424a401844520088400012d43e064bca80b7fc1e00ac498012d42e01ae40f0dd7c2605de41c012d42d012d44701ae43a0dadc670ce840e014544c16fbc0600ee49807e445520fe43c012d4320b4240f03e4c6100c74a404efc0d008dcaf0006cba00ac4af] _ i bound
  decide +kernel

private theorem finite_13_1536 (i : ℕ) (bound : i < 328) : IsRepresentable (269048+169*i) := by
  apply certified_run 269048 169 328 26 [
    0x2b2f1b808545b71c70440464bc04b508829ac64220b0a47f940701fb2780b24081f0b104030cc01bb70740c442b00c52f40af48c136d1a80f143003110d5c3c40402b12e84df44c05090580b2424277106813048803112358c0c43136d0e98c0c04592b0640c14ac05090a807ecb713bf20808842702372980f142b2039018a0bc1803b90640af4ab27f31489dc43403c50e40c449b01c12d4e354848fc900807345832990782d24280fff1d89dc40013bf0684efc5b40bf07804ecbc04c10f4051cb300092f8dadc24013b2e8b9dc0b,
    0x3052880c14b01f912741454b40009314130473107702414241703112680854c3050919400a4c40f570980704b32b2f0643e4c0b02bd1e80704a301fb3080c44142cdf0180af4c013bf0687c2c68031d0840704b004c11780704b700b93081304101f0b0681c344444f90280494ab220b0c80c441f06b91c80c445306b90f4184454031d0440af47000933040494bf13bf03407ecbf02c91f408843413bf1d4dadc3702b12f84efc0000293081424b802372a80ac4a705091840c443018ab2487c2c0001cd26441dc141bf31240af49f,
    0x2bd148a29c1c1e092687c2c0003b910977a40b06111785de4331bf30141ae4a305091981c345c070d1841ae4ab18e70a434c47f05152e808546801192f9020c600fff0984efc3427711380c14a402bd1a80c746305150380c14c403b91a4873c5f06b90b812d4b70119308003cc706b90b40ee45c8fc90881c347b19e316915341f04b50e4acbc17031117854748706111280c444332ed0d80704a401252c84efc27375f0440c44941e090381454b00221034891c181f0b1380ee4130fff0497ce41440bf0f40884c340831280c44af,
    0x31d2e47c2c271f0b1044f041702b13041c347803b921808843402bd2e915ec0703c50949fcc1305151644674a70147328021ccb151d0c414547b192f0046edc100b490384db43b220b0280ee42405152a80af458000032c0f14a702bd1e40704c034910140494ac1f9108418440803b90584efc0001472f49fcc0f02c9078ba0c4826b50d818441b03111f4abcc4002bd2c578f40803b91b40c443c04c118978f44303b917578f477031d0e808dcc401cd1b81ae44c36b7039714423349d0b80b24871f0b0351a6c0401cd1f87c2c5b,
    0x1cd0a80704c803112d515ec70031d1284efc3403c50d80c44470fff1780ac4c004b52540ee43732450241304088f81214fc742701c12a8f5dc970f5700814244404b50c40c743001193380c447f02bd228891c175de90b80c740f05091e8ca642b01b531829ac7804c10644efc2701cd2184ee41b0a6b1f4b37c1f2ab1008abb41003b91640b24132b2f1080af4a704b53040ee49006112789dc43404b50a8130423277103515343c3f1d06814545803052b89dc48f01cd3280b24180311314ba0c30031d1455eb45370fd0f4cbb46f,
    0x19230163f241017f102812d4771f910e8030ccf13bf06807eca8] _ i bound
  decide +kernel

/-- Every integer above 9314 congruent to 0 modulo 169 is represented. -/
theorem class_169 (n : ℕ) (large : 9314<n) (cl : n%169=0) : IsRepresentable n := by
  by_cases tail : 324480 ≤ n
  · apply square_divisor_tail n 13 3 (by decide) (by decide) (by decide) tail
    change 169 ∣ 120*n+169
    omega
  have low : 9464 ≤ n := by omega
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' low).mp (show 9464 ≡ n [MOD 169] by change 0=n%169; exact cl.symm)
  have eq : n=9464+169*i := by omega
  have last : i < 1864 := by omega
  by_cases h1024 : i < 1024
  · by_cases h512 : i < 512
    · have h := finite_13_0 (i-0) (by omega)
      rwa [show 9464+169*(i-0)=n by omega] at h
    · have h := finite_13_512 (i-512) (by omega)
      rwa [show 95992+169*(i-512)=n by omega] at h
  · by_cases h1536 : i < 1536
    · have h := finite_13_1024 (i-1024) (by omega)
      rwa [show 182520+169*(i-1024)=n by omega] at h
    · have h := finite_13_1536 (i-1536) (by omega)
      rwa [show 269048+169*(i-1536)=n by omega] at h

private theorem finite_17_0 (i : ℕ) (bound : i < 512) : IsRepresentable (9538+289*i) := by
  apply certified_run 9538 289 512 31 [
    0x887a000930e001aca030044943400049862001c1050065320080051c2f009be842002b10d0000001d0004640b000a38220137d02006e3a02800824130008c80c000b90bc0018617003ffc0c00043864001b50102141a0a80085408009498140116108c0005219000c14100010480c018ab08c0018a0c8008dc1f0009d834000cf020015a203000af42300c738020000f0c00046e068019ec17000a3832001b505c0001e1700060c1c00067844001470000059209000434080066e81a0110708c00cc6028025bc1c000c18220011905c005920080031400008b0802000c501c0057a090012e4040000884a001250300023208807e4410,
    0x9678340023706c0018a09000f1438000bb802001c10900078a0d00648c340015e88a02af302c0044218800314480025a84c00cdd0100021a21000d5c440028482c002370ac003f62280033c3c000e082a001b50b00003a24800824030009287c001c107c02632048004640800ccd8020262103c0096a1480abcc1f0018283c001190b00008a23000314330010483a0030501c0042a04800c14080008c85c001cd03c0024a0880051c270025a83c0000110c008fa12800434330011080a002c90d01c99e0a80333c04000da84a0018304c0038219000014400018e85a00663020004861e80046400000da81c00125010002321080051c04,
    0x12e685a0031111004fe622800824330015e8ac013410ac0036a1c80051c540018285c0017712c019ba010000145b0011b844002150500036a1d000884180010a84c001c1010001262a8006d45300388812002090f00046e1b0029ac0f0018880c000011600042a1d000c141b005a4872001c11300325e2680031453010e7874013410cc003060a800ee4430058687401e090600096a05000c740000568882002091300030607000464500018887a003110300060a2080031440000c18140031d0bc0003a29004a4c27000da89a0012501c0002228800464200026082c00f930ec0046e0f000704100016488a0018300c0063a0c8006d448,
    0x9e084a0022103c0063a088003145b000048d2003b905c0439e06800494330011083a02025080006221080786c270010a8aa01f910f00024a20800f14130030885a00ad114c0046e0a803e4c070028486a0009318c00daa2a80085438012e681a002091500505e2280070428000e080c0031d11c002322480e35418001dc80a057ad010003061f005de42f0011082c033a103c0161a0a8006d4580009282a00d310b0089f21880046460001dc87c019e300c000003080021c5f000e085c0012509c0039a19000c44400011b864001771400098218800ee430000e081c009ab0a00023221000c4420000088bc00fff00001a520f00046410,
    0x69881c0031d0100039a1c80070420000fd825e4a550600096a2080085410007ff8120020917c0077211007e441b000fd802002211300041234800314680005e8e2000651bc014d61280051c6c0038680c0137d12c0078a1d0014544b000e68ca002370ec00382348012d40b0011b8220031d09c002322c8115ec140010a82a0013b1a0026fa130005dc6c0018281c002c919c0024a210034a41c001888bc001cd0fc02a3a14804db4430018282a002150b00001e36800314600026081c002bd19c0023204804c6408000da8aa0031115c2141a07003e1c64000438d20000f1ac00232290007ec6701b5b862004b50dc0005234804e0c14,
    0xf0d83200b0d0cc00c221d001c344b004f3822001fb08c0042a2880145438012e682c001cd0f00060a14800ee4100010a8cc003050bc06f3606800af478000678f2000291f00042a0900006c7c0083b844001191bc0376e1300279c0402e5286c001fb1e00046e32800ac478000e086a0151d01001ffe3300051c6f0000d8f4039d103c0042a250008845b0010a80c00f5710c0096a1d00060c4f016ff8940023702c0024a2d000ac423000e684a002210900039a08804df40c0010a89c000111dc00a120500060c4c0035c80a00f9300c03c1207006fcc140028a81a0151d030013561a801c44240010a83c00d2916c0042a30807f9403,
    0xaec281a00119210055e607000014880028a89c0023718003f220c800854300028a89a004b51900039a09000ee46b001828da021cf000026821f003f0c1f002848cc0012517c0039a29004f0403000e08ca002150d00039a3480dc8c140011084a00221030002323d01299c17000e088a00305110051c62b0007347b0101c83a002150100096a2d000c146b01c6a82c0018320003e92250116dc0f0034c9020069f1ac02ef20b001454000000d9040051513c0077215001c3450000da8ec07d150fc007720d007b3c0c0018280c001cd1100039a2480051c74001048ac005151300096a390007346b0135a8720031d1b001f861300142440,
    0xa8e89a00a6b0200039a15000c445001c9484a033f50300044208800ee4400010a85a001252300096a308004647b003088dc001cd07c0096a2100a56c34000c19140030515c0059244800c44100010a8ea012930800077218800c444b012e684c0070d01000d721c8177a4089638c82c0267916c0062208805ed4170035c8cc006111100057a008012d41b0018884c0021513c006222d004f04200026087a001cd15c00562448008dc3c009b680c0002722c016920f0070bc0f0026084c0021513025fce2b00049468000e08da001cd09c00a1214807c2c2f001dc89c001c11dc007720c803e1c87001dc89a009e704c0023240803f0c5f] _ i bound
  decide +kernel

private theorem finite_17_512 (i : ℕ) (bound : i < 512) : IsRepresentable (157506+289*i) := by
  apply certified_run 157506 289 512 29 [
    0x36a4681e0904c00e083200f1400005622b001cd13c0092914008843b014d60d02ab1080098581c004ec970bbd20a801cd0bc22d081400c447b0038243001cd13002848a2018440b00a12428061115c138e85205474100038233000c523c025a862012d4000046e288031101c015e82400884381c99e05002151bc00928e2099d47306ed611070a905003088c2002e4930028e450002925001e2902008dc4c04b9a1e8061115002848940073410004421b004b50bc009d91c002e490002323e944ff0a002608120af8c140046e25001c121c000292400824880441610801cd17c011b8fa00f1403,
    0x63a0b0021521c010a92404df42f004423f02be314c01108740030c9f06d6e1c803b925016ff89c003149b014d6210010d27000e6834007048b0161a1900177260016493400c4403002324a846d704c27df80c0809407031564d003051b0083b87c00ee45b00562228050911000c190c008dc5f0078a3e8134104015b583c0088483009822f003052100284804004945b003f64d0050905001589340085493007721a812cf04c2f48854012d4380039a3680515090025a8b2a1eec04000004d801cd230227c8440046490014d60c813b900c0bbc91a007048000982428031103c025a83403e4c2f,
    0x7b9a028012525000629440dc8c470b2a206804b503c1c408e20891c04013ce1c820e10bc025a922029ac9701f860100d2902001108a2014245001aca088050915c010a8c400c44130030648801cd05c03088d4007047b005622b01ca716001e2854008546b00d721280b4902001dc864008548800022528031d05014ad88a00734330024a4302b2f10c01828e40021ca40039a3b00d312700260882002e4a30060a3f0023728001dc8f2007340002a3a130030525001e28420051c9700126510271d090035c8c4014242803d9e0d001251101bca85a00c14930404a05021cf1001a4882400c746b,
    0x94ce0d001cd1d001dc892012d4630042a37001c125c02608b4099e41c01f2604870fd03c01dc85208afc4c03f22030022123058d880a00af4ab009820e803c507c000795c005dca70063a068050903000e688207e74130fad20f001fb2ac1a4880200464a80062207000292b0026087200204ac0027654801772a001e29420b7fc1c05a36010050905c01108920738c240060a43001832600284842160046802fe21c82e3b0cc00c193a01a7c94014d62c801c1050028a83200884600044232805091f01a4882402d2407045f61d0061109c011086400f14880038246800b929c1a48802289f448,
    0x96a0b02cdf160011b95c0073413052b6008021529c0f6784c013041b0fad20280b4908000e691409884530259e188295b08c12e68220aac40c07b6604801cd11c01888321c274480012658833f507001dc90201c3480026fa21001cd1b058d881a008548b007724b00a6b04001dc8a409734180044213002b119c73ed82a00b24230010e59002210f0018e83407f94100077233004b505c01108c2113e4030063a1a8022119c0df98ba0b7fc2f1cfb60c833a109001049421573410009823a80183280025a8d4034a4070063a1f00311010035c8a200c749b1499a05004b50fc110590c00464a0,
    0xa1213003c501c01dc8d200f14200028e58802152dc07c38fa00ee4a00059222804b51700284964008844b09ff608834910d007e18cc0073468106a20683ec903c00e094200074bbabaf22d0023724001dc90400c14a800e1a4a801cd1f0010a81200af4230077253001cd150115f89a00ee48b000965d046d70ec0fc8904240740300e1a1f002092b0157686a014540801ffe0501383120000e97200824b8025264081bf314c008c952007340302ef208817b524c00e68b40d2442300a2a470051503c38e382c0117cb7003825701f0b0a0015e80203f0c0c0023256802c90d00f0d8fa0000cb7,
    0x7725e8030529c341582a11a6c0c0019e608596718c157991a00ee438132b2128004530c005c98400c7410056d6108022123c0ddb87a07f941800d7207083a507c01e28a207e7408037e6110295b08c010a94200c444300102608022117c0164802014541800a121f0262107001108d200af4230019e5d004c12d001829540dd7c7c019ba52805151dc1a4880209c74000042a4a803110dc011b96a07e4408026da06801472cc01e2804018442b00d724b002372a014ad88a0088430052b600803c513c00e694400884500030655003052d002608c4007ecbc0063a2e803110500110814014241b,
    0x96a5f0454d1bc1f6480400c445800622570061105c14ad8ac0b37c2f00382568349119c00a397c03f0c470000664803c503001e28f400ee428007720a832ed2f00188892177a4030060a4f0021525c00e096200c440800d723b070f103c018e804013042b003066085de929c101280a0033cc40018a628051501002848120abcc2c02f6a14822bf000159784c00c448b00e1a2e8051511027df84a012d43000a12070031d0700188974007348000622068031109c025a864632dc040039a570220b14c101c874006d4c00b49a07002bd0d0018891400ee4b30042a5f0017730003088640003cc4] _ i bound
  decide +kernel

private theorem finite_17_1024 (i : ℕ) (bound : i < 512) : IsRepresentable (305474+289*i) := by
  apply certified_run 305474 289 512 28 [
    0xaf45600704ac00af4120dd7c2c00c748500194cf014247a164ac3f0e2040600c448c00c14ca00884c3041dc4101c349701ae4210dbcc1f00ac4cd008dccb0184429054747309884150060cc0002f4ce0de9c040678c69099d40703374b10d244230abb43901454570838471113e440014245d005dccb00f14c1170ac0c01424b60ba0c3000ee47200434cb04b3c6a013049c03ffc051c2745806edc2103f0c8300c445201424a81c80c0900824c700734810f5dca70a56c12002f4cb0dadc96266b410163f41501c34a4014243104b3c3c008843e006d4c40088409014549b,
    0x8845d07d244405fc426014240000704ce01ae44c0e35499008846b00f14a6008846c07b3c7500ee4d0013047e0abcc20014548200734602022c3a0d2443400704d200884530678c0200c748700704d100824d01c9042d04df44300ee43a00ee4630024cd200f147c008dcb6177a468ee6d43100734842df741a0abb47400884750bcac2000ee40a07e440302d242200c449401304b100f149800c44b500314cf0060cc601304a0014242d014542c00854ca01c34180012cd100c44640e4a42a078240700c742e00464cc2df744100194d01f4543600824bf0738c0d0088448,
    0xee40d01454cf00704b90ade473014247507f94170de9c1d03f0c0f1020c1a00ee4ac00f14420d2442300c44460873c031b7d43e00f14101647c39012d48c00af401099e42f00c740e00854c700c745100f149b099e40206edc1b115344a01844700a56c0100ee42f00b240107d24180b73c0a1299c0b01844690a56c670882c3106fcc0017a44110060ccf00704d517294770d2440104df41f06edc41005dcd30024cd6012d49b012d43d014248400c744a01ae42b00494d503f0cb04bf9c4507e7430080942201ae44f00c7421099e47f0a56c1200c449f00c443200c4488,
    0xf144d008dcc800704c9007349b012d48500ee4cc0af8c1d013047000af4de014248f00c74520033cdc00c44dd04df41b00af4121b7d42c00c445500c740f007ecde0b37c6c00ac4de3322414014246a00f147b00f141d00884dc0d24412115340b00f14b5141cc0001ae44100f14bb00c448d054745c0d24401008dcc70051cd20ade40403d5c16104dc5f00ee4d61f454b70c5040d00854bb05fc41900494d700c744900af4ab0060cca00c740700824d201304800145416012d48404df44e0ce84b800884ae0abcc0800314d90e13c5704efc410a56c2303f0c06012d46b,
    0x4df432014548c115ecc500494db04df4090a56c2300854ba00c14cb06edc0a012e4e0099d40235324130b9dc420acbc53250ec3600c74a811a740500af434014543901304500b73c4139f6c60079141500ee42b014243603d5c28080e40a08384000a56c1201c34af07824be013042000c74be03f0ca80a56c4500ee47300f14ae06edc5300734e2013044b26564051c3c44c00854b10184438012d45e070bc3300f14591953c1f0d24445006d4d700494d901424d811b5c4100c44df080940e00af423006d4d600c440c0051cd5013041000f144e00c447400ee46117e3490,
    0x882c6a07e44b403ffc3e0af8c1c01ae4c604db447012d45220e94030024cea005dce80d2441211b5c2c00494e5080e45700ee4b9008dcbf07824110f5dc08013043a04efc270a56c0116004070b7fc0611b5c14014244601304cf1f454290e4a488119ac2207f941400af40106edc0f012d4ad00c747f00c446907b3c4c064bc11014546f029acbd170ac0403d5c1a00884a4012d4490b37c77014246e00c44970184472014548307e745e00c448706edc3505fc45405ed43a11684170024ce600884c00f8ac1a00ee41c01ae45a05ed46400c746d04db40c00704da06fcc04,
    0xf142607f941c0d2441200f14e0098843d008849c20fe41a007ecef099e44100ee4ec0d2440115eb448013043500f1494012d4510e20408006d4e501844840e16c550051cec01ae48d00824ec0b64c1d23f241800af45600ee40705ed40d0073408014245507f94240ce847a01ae47011a74060033ceb008849107c2c5c1f4540e289f4ac0030ced1299c6f014542e00ee46c012d44a00704eb00194ed008841411a6c0d12a8c0400ee4e600f14dc04df49d2d6140800734b50acbc0001304aa00464e8008dcda00194ec04b3c550145493160043e01ae46400494e100494e3,
    0x1c343600f148f23cb41900824f300494e6097340701c345101c34830891c0a00c44cf008dcee13fec0708094190dbcc100060ced116dc8f0051cea20d440400f1499339d42000f14d6008840c00c747a012d4d300ee47511ec41400ee4a900464f0014246500494dc00824ea241f43b104dc79012d42401c344a014544019fbc220acbc50182245200044f3099e4210000cf301454c9014243800c448e20d44540145462064bc14014248d00f144400434f118c0c7c0012cf200c14dc1192442008dcdf0060cea070bc180ce84290b37c0c00c74ae00af4ef07e74190184463] _ i bound
  decide +kernel

private theorem finite_17_1536 (i : ℕ) (bound : i < 512) : IsRepresentable (453442+289*i) := by
  apply certified_run 453442 289 512 27 [
    0x26084a151d0f06f4e3f00ee4700967842808b10001727d00734db035c83a00cf3e06e460f00af423098584425cd090078a7900ee4b8018894a13830ec33c61f0a56c67131081c051525c441603170ac8f09be84204b509c0a2a14899e42400229f204c10bc044278a8b4400010a99c06110dc057a0900c742001e287a03c515c042a79041dc04028a9da000f3e0057a0080c449314ad824349119c37e61680494e001dc93a36b70ac0a2a19175342800629ecd6611700982308d2447807ff894050931009822128bfc1c011b9a21fe503c0a12490de6c4f,
    0xfd33904070d2b0039a7080884e33f3284a01b53f003067b18c0ccf02608cc070d110077248814243301dc96c0f930c0046e6b12c6c0f01e282c1bf306c4b9a2ca13d42801e28fc05093b056f21d01ae460030899c34910d0b7de0a865ac0700e09fa04b527c09822c80c441047e486c03b905c0c22650729c0c026093c25cd07c1ffe4b006d4f801dc88c00cf3ed203a0100c74431f1086c04c129052b62b00ee41b018884c04b501004425881c3408255182205090fc6ebe0e814545b1579872130b02c077260982244810e780400813ec063a4c8d24423,
    0x2609da0509170063a0c841dc5703868ca03b913069220900f14fb011b9f2070d33c0d721900704e801dc9aa4a6724069220089c7448030886a835113c1aca13006d4fb1b91904031d0fd06a2148007503018e91a050911c042a6c905cc27030896c835113004427c8a56c3401e28bc19e31a0404a2300f148b00c19e406b92fc05920080ee4f009678345da101c098215165440b01e284a01fb400046e7680ac5000a8e86c2e770e07cce2f013047b028a80a37232804b9a10880949c028a90a01b53fc56f20100c742b018e9aa05093500622608142463,
    0x38f688c01cd3f0325e2f11e2c1c01e28ea3881110692200808dcf4242c81c34910d00c220483ffc5c171d84404b50f0096a50813048b0bbc962010d41c060a78812d4d815798c4acd70c00a2a34814249b0df98d40221330063a5c8b7fc97399e80c031d230325e3300704f3025a9fc02c90d00622210060cfc0067a04050915004422500884d02ae685a457b0ac096a548e13c0c025a99c0611190057a090d244232df7832021539c078a688a56cbc0086a0a0119410057a0089c7418131086a04c101cdbea4b081846401dc91c070d15c0006828b7fcc4,
    0xbba14151d010001e870d244230fa484a04c1091004208a0d44131ee682a009342cfad259035945f47c080a02c90d02682828d2740801889ac02373ac096a1480f1428026085a04b51dc046e7301ae400179589402213dc04426495074232533884462f10c098268899e42c0c97814031d1706922008060d0747e48ca381304c26fa1701454c82f1e81a04c11b0036a85041dc0758e1804385b0c00e1a1d07d244b0043a1402bd0d006228100b242301049fa05153900232808af8c7f018897a295b1e0096a788b7fc9c0e17804031d25069220911c7c24,
    0x28a9aa04b517d28763f07d249300fda220fff0400e1a1084c2ca414ad91204b5390063a5091a6c3703088cc13c111c063a05083840300a3a1206b937c6922090e4a40b030894c0f931400a128501424e801889aa8fc917c063a60813050818a08145c5107033c60e81c34cb09be92400814402fe21e87f941338fc83c04b51d0039a84b39d47b035c9ba002943c063a7523f24830f04914031d39c8a9a208bcac7f01889da33a105c8a9a1880c15081c9489a271d0700a2a390142468db828022dff061986a01012d4a3015e88a031135c024a7d01ae403,
    0x19fa8aa001145cb002010b7fc07035c8fc34912f0a83a0081454f3155884201834207aee0f00b2423028482c1e57200098238ac70c0f0c978345c510bc0e1a308786c2c1576812011943c078a750d24423234e8aa050903c9f7e3289dc440035c9ec013b44c077284aef04330bda8a42d93020059209002e5132bd684a1f0b080439e0e80c7470028483c04c135007726c8adac57171d9a2295b08c0d7234a8bfc7f010a9dc203903c046e873aae4882d0d8043d7720069220080c747b015e8ac04b52b0057a8884efc1702608ec03b939d44fa1481454bb,
    0x18e9fc541d0d0fa2a048051d170bda8d206110fc042a80812d42b16e789403b935dd5723501424c014ad824220b04caf5a1523cb40b0049a352fe708c52b622870bc0701889ecb5850bc259e06814250801889cc1bf316c439e0f00ee48001889ca1f4903c096a8501424431a4888a03c529c02ee8a87e7433028a83a04c107c7c5603008251001e28ecacd71ac0c220101304bb01109aa271d05c69220088afc0f0ff283a00874600d72510873c2c011ba0419e304c2a3a208882c1f0c978f406b935c394e128b8ec8714ad80205150dc709e030020517] _ i bound
  decide +kernel

private theorem finite_17_2048 (i : ℕ) (bound : i < 512) : IsRepresentable (601410+289*i) := by
  apply certified_run 601410 289 512 30 [
    0x295b2240de6c0b05c510c40de6c570295b0041299c20002373f4115ec4f0031d09400f14cc046d7194014245800183448012d4d70541d00401304db004c11b803e4c3b0151d168115ec4c004c103416fbc30006113c800c45180070d0b4014242f02af339401ae4a801bf3104013050c005090a800c743b0376b1641299c9b0070d3440e35443001cd43801454470009347449f04600192f0a83ac341c0709d1a40046513004c12f800ee484013bf21800705030070d3b4012d447006b90e805fc42f0136d4340a56c2302b2f01800f143805f8d1b4213d424003c506806fcc4c0349111400c450701e450f800c44c3,
    0x10770281638c180070d008014542b02247108099e42b000c548400f141b0541d1580142407004c13840738c5c001fb4880021d23002b14880e35458001cd414018442f0541d004012d448003b94580ce84040151d1a4008dd14006b939407824a30295b11412c6c8c006b92f4041dc500031d208013050b00f93028007050f0271d08401424f8000874840a56c23013b913800f147308fc90b4008dd080466b014212841800fff1041b9cc40004b51c800001210457b0a40145454012cf0d401304eb003114380dadc6000305448178f403034911580a56c78026750241a0ac0c004b53b8012d4540295b3340073518,
    0x70f121800c74c4072410e4000a5280295b04803ffc030295b334005dd2400611054142bc0b0011948400c74600295b00415074340013b49800b2423003054541665c1b013c106801424a3013bf0841822417006b91840060d1f01f490d400b24670031d10835984380138308800884e701bf307404c2c040b8d90180abcc0b005091240060d1c127c1014012d497003c52e8012d453003b939408afc180013b49403ffc1c0349137800f15070050902846d54180349115804efc28001cd4081507423033f50b81a28c20002c9488008251b004b50b401304770349d18401844db004b543401ae41f03dcd1080a56c34,
    0x375f16811a6c0b026750c4339d43006b6700801304940010d4a4000252c02d932282d76484004b52e41c51443003c50d80b7fc83004b50c41600400001254940082527001cd468000752b021cf0c40142514026791d401ae5030541d114169345c047b11480e4a418003b92b40e2041f00f9311800ee4fb026750b801ae49f0070d1e80dc8c0702cdf38823cb42f000054a8065ac04002214580060d28000b94a40a56c67004b53941f5a40f002c922401304130051525820d441703491004240a433000814a400f14f70061138413feca40031147a335444301fe51c400ee50301f9d07804f042f0050914823cb403,
    0xc54b400ee4cf005091c401c35180192f2440073507085f102800f14c00907d038014243706bdf07800ee5100192f1c403e4c40013bf07408afc0401bf30a819fbc2b0031144801454480070d1b800c74c70541d0481153468001254b4029acfb003c52a8008551b003b92f40f7345f0541d004008550b0733d254014550c003c50e400c745002ab11e8014246c006112480786cff0022143808094430070d3c400c4508005091f401454f40050928811a6c44001b54b4012d4b4001c1464012d4700051501800ee51c0031d48400c744b000cf4a428bfc08002b14440e7443b004b529801ae4e40031d1641b9cc1f,
    0x3c545801454dc027712e83297c370031d1d8012d4cf0061112800ac53308f812580001534038810880bbbc0c02dff18800c452700509144178f420005092141c7e454003c50a41f5a4100070d318113e42c004c11240b37caf063032e801844c402b2f1380049528006b93f4018446c02b2f1340e204b8005151f8115345f0061106401455080070d43406fcc1301f0b1f401454530295b22401c343c0050912801424a0127c101807c2c43002154a82446433006113f8013047c004b50a80b07c2c0220b088004652c0050928401c34eb000274c4065ac18033a102815eb430038810141507467003054a4012d450,
    0x31d2940082534006b912400195382e4a90680dadc030277110801c34b3003114b407e745702ab103407c2c2c0031d2f400315370070d3880de6c9f003c51940070527003b92e800c74cb0030547835ad42707daf0740073530083a519807c2c58034910040f5dc3c001474c80988407003c5204012d52b000b94d801c343f037230143fc74b8003b9498014248c0541d0040e7446001e090840060d2b0061114400f140801ecf0080b7fc000709d0080145470038d501800c7417004c1148213d44b004b51b80547497005090e4012d4080051509401c34b70023747800af533044f907831d5414034910040fc7460,
    0x1474e800c44ff0591f014078242f03491114160042c07e650e8002053c013c125401ae47c013830540142450099590b8070bc00006a14e80fb241305bef1a416fbc3801fe51481c71c1c0031d4940142464006b9024339d46b02ab11881153427001c14c404df4bf0384f08401c345f006b9148014244b004b537415074340220b13811a6c2c02f2b08801304b70b58500800ee4d00001b4e801c34a7004b51a800f14f00295b04801844dc09ba51a4011f537021cf1a8012d43f001834d420084130295b004175345c0001d4e400f14a808351074012d50f001254c807f9408005093582df743c003c51880ca6533] _ i bound
  decide +kernel

private theorem finite_17_2560 (i : ℕ) (bound : i < 512) : IsRepresentable (749378+289*i) := by
  apply certified_run 749378 289 512 29 [
    0x69222b09ba513007ff83c000a54000c22830001b5000bda82a00c75030764257006112fc01e295200f14180c7e62906eeb04c03089320f5dc5f009824701e091c003868220af8c07006228e805094dc00c1a7a0adaccf0325e048021549c41a88720de9c070e1fa068592b1001c9480418edc7400a2a168050905c2a0e93401304a8052b600806110102c00932249a40b003829b0013b4ec1f8e80415eb4430063a870070d1701ce89b20a56c3408a9a13083f901c110583c00f148000772830031d45001dc9a20786c0f00d7293010773ec028aa4201844f304416208375f0400ff287201844e0,
    0x4129f003c54d01a4880204e0c0c00c22430709d49c5bee872002e54300c225a844f91bc0260804080e41313552270a3cd0bc0182a8400c1538033c61c83db33ac01889f2008dd2c0b0021702e83080025a8e20b8ec0400c226304b5716c330185c07f9430069222b0031d37c1a488242f0540b03c8a190050909c33f783c0f7341000036a1002bd2f01a48802008850b0060a9e81e090802a0e824014252b144fa0b004c14bc0386a3200885300042a9a8b7dd17c02608620dd7c0c0063a6e8314112c00c1a6c1c2a40b00a128a820e109014ad88a00c74b807e3a0a804b5170177787a0d24478,
    0x60a9b0020951c103080c0b37c3c052b600817f10ac171d81a008dd3f0fa2a1a8061137c09df8fc0abb404200322a8295b08c138e804163f42b04072030388111c028492200ee4d8056f213005092506c9183a00ee5131074a1e805093f0028aa02013048819cea0f02cdf180008ca8423cb43000c226e803c549013b88540d24423052b609002bd510010aa6211e64400077276802214dc025aa4215074780096a32803054fc01e28e4007354300022a2802b151002849e400885180096a5e805152fc0110a72080e40305c766d004b54fc00e6a82008dd3c0024a9b000cf50c133a8220de9d04,
    0x2132213094ef06028398ea01c351011f923b003c509c0260a0203ffc1f05d060d01ce30e0018e9b20d244780078a1a83ec9130227c812078246c070b625083a503c566b85c01454eb0277e2881f492901a4880201425230036aa3033a1070016482416154081810e28838811522ae680a01844a00b9be1c8051535001648020fc74300b8a20e82c1f04c03869320a56c3405a12010061103c01dca6211d3cc70096a7683a250b00f6783a01454330277e250220b2ec015ea220af8c8c00a2a3b02be300c0fa48042d764280a83a2287d692302ca889201454c3052b609001194fc00e6a64142bc14,
    0xfcca4b05acf0a02a0e8022ef04c0009825b01f0b18c025aa940003d4f0ca9e05004b52dc025a98400ee4eb0060a9f00f9310c02608d401454031074a37034910d022db87c0dc8c2c1074a2f07145030083b83a0dc8c6402a3a6a83141000253380a013044800a2a370023750c4cac812177a48308f6206804b551c035ca620130428004429f003b93b041a88740d244780b1c625003c513c0188a820184450033c6310478b00c0284882164ac6f0817e0480147520325381c150747804e3a13003c51301bb581a01ae40b00382a2805090902a0e912177a4130078a0304b5730c0308904018444b,
    0xc22128000954c0e178ca08afc970fa2a330277105c2df787a0aac407041c232841370a002848b40f7340b0063a8f08fc903000e6a6207914b70036aa6801b553c1579a3c07f9418109421f001475400110a6401454500c1121701e1b0a00bf881a008dd4c00232a6837950a0018e9e2002e55000102a88051501c1a48824116840b0001ea8806b93fc00a3a9a1f5a48b06e461c82b2f02c0386832014544b056d608827f308c0188a6401304530fad2068031d33c0308834014241006ed6010541d2f0115f82c00c453b00a2a4a8ca5f06c133c81a06fcc2c0a83a66806114b027df89a03ffc04,
    0x57aaa8010d550030894401844f8057c611026790e00067aac004ed540078a33006b911c0386892012d4930062292803c537c98f68b40e2043b03e920b068df16001dca7408384bb052b600804b535022db8ba008852008a9a028295b2ac1a48824014546800382a70295b08c480180c4a5c4730b2566d012cf4ac01e28620e204480078a6e8070d4f02c7186c012d5130b2560d058fd09c33f789c00c453000e1a7b005091d0160f81a012d4f30dce6148479907c026081223cb46b00126a90008754c11058fa0130518071024b003c517c0086aa2000a553052b6008541d0d007c981a12d5c4f,
    0x55da1882dff26c2e1584a04ee42f00a126e884f501016e781a00b242300126ac81e5702c028a8342d7647300a129a801c153c0182aa2104dc0f0039aa305c510102c9580a0882c4706ebe29006b9150110583a004954b1aae227003b947c23cc81424074631af6202804b54f0016482400f148300442a2884f51500c73aaa01424bb0e13a1b0030553c03868a40abb4c7226121f0021555c01e2a0415074230e406288050921022bd8ec15eb4100457e1c803c505015588cc170ac3c00592aa800c55500df980c0b7fc142502a0681ca706c0110aa401454e80028ea881e091ec1ee6a2400f1493] _ i bound
  decide +kernel

private theorem finite_17_3072 (i : ℕ) (bound : i < 512) : IsRepresentable (897346+289*i) := by
  apply certified_run 897346 289 512 27 [
    0x3e8a84af4310fdacc2190145443018ea6a03114d0010eae81424c3384e80aa27d070063a7c8073540387888c1e0916c404a128fb24582a0e88a03c51d1335a3500735531b91804023754c7c422d115ec1f898482c06b9331ff8a0884a4d5714ad80238d50bce67a1100f1523018ea5c02c90d094ce1f04e0c5c0260a3c03b93fc0982a905ed4fc010aa9acd311dcbd3a0c80f14c31ebb804050937c0e1a45014543b0284a5a388103c0d7249000015b026098c1f9d11c0772a89f454481f8e90c01cd55cd1be17012d5100308a9cb58509c70b616963f440,
    0x13b880a72b712c063a69008555b94b884a06b9030000ab080ee54b0284aac01cd53c69220080c75230308a2c04c131ca83a090acbca401e296a021557c385e1a80f14bb2cef84438d5050a83a00807353b3451914061125c3cae028ade4e3025a93a00c55700982508af8c942e288fc2f2b02c67ea248b7fc0c2f1e80acc3507d1e9e2681ae4b30e71814a2d103c8a9a0d0d245002ae680c05091dc02eeae899e44c0f2296434910d0060aa50b7fc2c227c81a26b502c1f267e81304730cf1814013b56c1f261f008dd570008abc01cd4f00a2a94ac70c7f,
    0x18e9aa295b2ac5c7647116dc1c13109fc295b08c4d6a2a8d24423204189233a145c0a2a9d012d4d30fce8cc63f300c078a248000564171d85206b9070a83a0901c34c8030882c031d3fc325e0b00ee51b018e9db31ed050a83a00814546009dc81483510dc0a12a51f89c440104aba5f39330565e07014553014ad80257ad05c6922008d244ab030892a02c919cab9a7528b44080ff28bc72b7140096a8c814545803089ed31ed0b055627311d3c0c028a81c01c155cacea5d008852b131085c031151c7cce628073548661a83c5c2b080078a3500b24ab,
    0x3089fa06b94500622b08024d67493486c04b54dc0e1a410838418171d894ebb50dc692288805dd67015eacc06b94bc5bfe1300c751b00e0aac220b3e00a1290b30d400038686b27c101c0c224080115670158acc031d3f0702607007354b2a0e88a01b55916d0224812d5380110abc34910d005920909ad40f028aa8a1f0b14c8d36430aac43c0e5387203c505c078a290130403674080a37a70cc0982349cbd40801e2a2a01255705b9e0a98c0c0c2c0089c06112305bfe0b113e403205f83426210703c36070e2040b03088ec295b4cc018ab08043563,
    0x1e292a04c14f14766070ec8420392084b32412100772a9014248b253383237231ac0a12a1000456b755c83a2dff04c0a2a7c80f154003868bc67ef0ec8d360280f14a00188acaa2d1110036ab4b39d40000c1ad20a6b56c0d72690dc8c4763d485c04c12d0003ab500825600188a6a01475a0018ab481ae4902b3a80a4fbf04dacc234a6aa43801e2a5a05094bc063a9880f14d0030885a2e3b080439e9b00c753b27df9543f1d07c70260a808dd5c010aa9c295b08cb94a14a3f24280386a0a80c90bc039aad05ed4bf0188a5c203901cbe721080f155b,
    0xdaadd1bfd05c0a2a9c80c75680104ada68a314c096ab116004c80bda9425e9103c096aa90b37c27131083c05092fc692200a41c448101c8dc061107c89f2150d2442300e6aba2b2f240078a74813042b0f048047e270edc2521101ae43014ad80203c5430078a7080ee52b227c8da474f2a11e5a088882c1c0260a0a01b559c6ed60307824072d0d87401195b041c204818455b028a9fa13b90ec0a12a48142518016488a68a31206922008082568236b82203b943c4cf24709c74501b5b8125e9109c5bfe07012d4bb2839884021559daf6205012d550,
    0x38696a58010f009822501c34d0171d84270a90b0096a7d241c40049348ca7fb501c078a510082570138e81a902915c098249294745b03868cc031d4100d72ad0142520025a9fc0611071d8122881304b32c7187472030ec0a125c95075002ed08cc7d1511c5bfe06ac70c14107080aa2ff06cde4e0a81454fb01dca6c03c521c0232b50f734a33e8a82a660302c0e1a111c3c4486d7684c05152500a2a40a05ec1f09df814031d39dd8122500f154b48bc82a7d69171797a1128b441800e0ada05094f009825d0145498038693a04b53fc6922448184548,
    0x393d81405155b1c252150d2442322d082c01b55d00a128c8060d74025a9aa5de90bc0186ba8aac41f01dca5c64a7200e13a1ca45b4835ac285c031d4bc0d720d265641300bbae25e3d11c039ab94015403018ea7a13b9180692209006d57314ad82404c10fc394e135bbd45b01dcaac192f0ac692200913e41b0260abc478b340098228ad7640809dc884271d030a83a4481304a0171d8e45bef140078a8917a441815798342621010078aa080075731030812022151c046eae919242b1a4888a05151dcaf5a3c81ae4f00bf88d4d6b507c0a12588070570] _ i bound
  decide +kernel

private theorem finite_17_3584 (i : ℕ) (bound : i < 512) : IsRepresentable (1045314+289*i) := by
  apply certified_run 1045314 289 512 30 [
    0x15e407c2c1b006b90c40e35418003c527801ae47f006b93a82022ce40107732800af5770a42110417a4410004c13d82b35c63001835b415074ab0050931415074670070d2e8007ed77059d30c40142547003b95840b37c9f0375f1a401c342c0070d4e40088553113090740a56c23003c5348175342000515358008855c07d151c40b07d27063b7184099d414000935d81e12c3f0061107401ae4c7001475d4118bc2702d090a820e9424005152a8240a4a30030559415eb42c05da13c404ee414004b54580073554004b5564013043b0295b2241c27514000455d81980cac0295b0040e744170479924400ee553,
    0x83a5094064bc080469b038013047002679068000157c073a90040184568001b55d80a56cab005094680e354530031d5d404ee408001b55e40dc8c0402af30e41192444063f30140adac3c005155b4014541f0e1291c82f2f408006112140882c48004b536801ae428010771c80f8ac200192f2d80130400002155d801ae50c005155c40e894680376b1c40e04cc00469d0080d27488046d7024013045c0295b1142df753b0050933801c356c0388116801ae46b0031d3f40782410033a10081665c0700611594160045f0eb0d1e40a56c34022bf0a4213d49702af35940046573002095d401844cf001cd5a800c7530,
    0x2b791b801c34dc03491048160040b002155f81192457003b95240130440004b5414000457f0013b5f80130430002155b41a0ac330070d5c411ec43b050731241c7e487045b705400c157b005155b8065ac13004c15680b37c7402c1f0a401c3437005093e40145570033f50f400f151402af32d8289f473004c12f41153447020390e80130460006b93381fae41c0295b15800f14cb034913341f4540f01f490c800c4578000655f40882c53005153280988400006b90d400b2467020e11a42df743b0220b24400f1484003b95e401304b80051523401ae48f01bf30b80b7fc3c0070d03828b4404003c53e400ee528,
    0x94ef16401c34ec07daf1781020c0c004b54940033d80002375b400f1513003c52f801305140a4210a417684280295b0040dd7c20000006081647c24006b909808094330cc350a801c34e00b5851b40184427036f30f43b34c2f00509318014251c0031d5080d24478017f1064018447c04b57074150742302ab114400c75170a27d16401c3410001b55f4013054c03d77058014256b00515398012d4dc004c15882031c0c004c14180021d80047990a40795c6f00509594008dd6b0022154405fc48f0295b00400ee56f001195e801424b30070d454012d4e7070f1008014251b05c510d8003157c004b538804ee417,
    0x220b064014543c001835f80a56cbc0541d1140786ca00541d004008258007daf128018447f003c53a80b7fc17003b95f801c346f034912243648c14040bf0e40d244bc01e09098012d5530013b6080ba0c83001cd588013049802dff064b150423037230f8013045b0a3cd078008857c006b91a8018455301ce30682f44407003115c4113e498150c50b80184424006b90441728c1f0ce8125809c742f004b554433b2433001cd5b40a56c23013bf0b40a56c34002215740882c1801c2f278004957b003c54f800c457f03dcd088251dc140220b068002058300611528012d4e01093d2f80a56d00006b90a650b0c04,
    0x611038007ed880051502401424e00ebb51540882c60020e124800c15780349137807e745f033f51a80d274480295b048014256c004c15040e3540b006115d401c355f001b56081bc9c070295b004014541401ca705811a6c54006b931400f158403e2b078241f453005095380b8ec00002156080073578001cd5f43aed42c005095c8008856b003b94f401c346404aa321815074230608909400ee547004c10a4012d57b006b9198008857f037230340060d84004b543401424dc033a132400735700295b0480de6c03013830741302c6f0070d01823f24a7056c90e811ec4600295b00419fbc200541d04800c4558,
    0x295b2241ad9c38001c16280003d8c0262137426aa407000c56242c9dc0402b79034014255f003b95a801845780541d114014257c040830f401ae56b00237624240fc680010d624004358b02b2f14815eb42701c2f1f411535180013b6240adac0802dff23817a74630202506401ae40703723174013046b00087628176840f034912242c70ca7006111f828b442c0002962801c350b02eef06833dc4ac0349104800b25880000962820d449f003c540401ae4730192f064334c44700125604006d58302dcf0880678c00006b920400af58802b2f12401424cc0943b15401424d3001cd61801ae54c0471f0d80678d04,
    0x262121416b3c3b006b9344118bc4704c0b0440b7fc20034910041020c0f03d770a40791400004b55e80d24423066030881c27454001476340738c0405de90b40988414006114a809dc41803e210980dd7c40058e30b41b9cc14000b9634004358c0000f63800f151b02b2f1440882c200070d36400c455302e77128014547c034910481020c1701e090242c7fca004b1b3d80e7442801f9d13804efc380349100400ee55001f9d1340085584005095c41c80c0f05801298115340c0220b0d40de6c0700237604014545f00209628007356802b2f1280024d8b037952d80ca6588005093b80e4a42400237618002058c] _ i bound
  decide +kernel

private theorem finite_17_4096 (i : ℕ) (bound : i < 512) : IsRepresentable (1193282+289*i) := by
  apply certified_run 1193282 289 512 27 [
    0x11bb1434910d08e3e3280ee55b02849fa01cd6300c22c101425781579932cc35110078a6c95074783739804541d0d0a83a093889420159783205152104c42010e4a410035c8ea03c54dca83a0080ee538035c87ccd310100d72390051d8c5d6882c4fbf0c037e6bb12d5c0f58e185206111d04d6a0e9299d1c00dab1c050961c0412c48d24423035c84a070d090098208969348823178e2469d1705bfe1e8073583654d87271a50710be2691507423035c9dcdbe90fc3c36068051d8f00e0b0c0311590af5aad0073580025ab0a070d0100982c4808858b,
    0x38691a44f90bc5e561728ecc1c1b79844822f00009823900c752b026093a01c163c6742550e894581a4888a0611470e75200b6d0403157997205093dc063aa09302c27025aa8a03c551c096a80806d5905e5e82a06111ddb2460a818452301e2ada023760052b66680ee5730c978f49c4d1b00a2a7901844bb035ca7c1bf30803c121a80f156b4a1d83203b94f0024ac481c34e30f859840305630448e268678c84028a83c04c15fc078a789f89c6c1a488ac04c101c82e6031507423018eb1a907d33ccb8e3724074b8028aaca34913bc0c22608fc7403,
    0xe6aea4ffb12cd0566a8738c1c1a4888a04c129f1af22901ae5831a488ac73a90d06922090dadc0c0e17862784b002132220813057b026085a67ef1ec692200a4dec0c2a0e8ac70f101c0442b880f14e327df8321e1b0e0098268812d593026083c001165cb002350a56c3400e0b1c47b101c67423481844b30104b2c58010fc6922449c2a4eb0fce8fc462f06c5a361aa3f2403028a84c01c161c4416331cea42323c589222471206f360296fbc071f6489c630318cb8a20c84efc0f0182b1c2d1b020b256728a56d77011bb2290711500a1274b39d440,
    0x227c81c2b7913c0d724507e7450025ab2c926927c40c20a81425030067b34001b66c0e1a590dadc1c2ef48dc37230416d021535ad420962682c63b71a00172cd06fcc4c23d882a01b565c0442b481305082a0e8ac349119c6ebe271cea4230f858647203040bbd220812d54800fdb329ba5050078ab900855830260a8cc0c318c692209384a40b14ad912061163c52b622a51dc871bcd8420515290692200b297c04713c83aa2d125c0c22ac813049b48018e4220b0004e3a1901c348b2ef4a0a03c5350028eca970ac6c2c71804050955c0c22348ddacb4,
    0x260aac031159c71aa05004659b028a99c04b561089f2c48184438010ab2c051521c09820d2d6141319d083c5a4d2903d9e33007059801e2a8c58fd010024ac9104dc2c0182b1a59d300c52b66681ae4eb0110b0c2dff260394e4281424f00014b3b0a3901c0036ce8891c44028a93a630302caf5a310030d9c98f686c04c12fc0c22548bbbc0f1ce883a34910d081060f080941f030885c31410a0448e13008559002849ec58011707c561281c3523387e80a02216116daa409020c8f028a88c4a67320039acd01ae44027fd90234912f0693a05159d400,
    0x47e49dc04c139c7aee32813054b030891a031d5305e56368882c6f0040b42cfc501067ea0480ee58b27fd9649a55030fcc62681ae45b1012864070d41ce7520081455531a488ac295b08c0e1a810f99c8f018eafc392903c41c20d09c7428384e82a070d1dce1521101844330260a5cc6ad07ca83a090af8c17035c8ec02156300c22749a37c3f5be88ea5de941ca83a00813055014ad8241e1b18c56d61b01425283f3285c220b1ed3aaa313598518025aafb6f490bc046ece8d244784a1d81401cd6719b0a1c81ae420028a8aa784b0c04b9abc9507533,
    0x2d0d832349119c0772c90ce84800386afc06b957069224480c159309c18128f4f06067420c813058302608dc020967c457e4b012d58b01e281b5071030e7524481454bb028a9aa47991111f92248088580155884406b93dc4e3a348d2442314ad824001b68c0a2a491302c740182b3c7dbd0bd074a110f7340014ad802070d55ca83a09014252b011bb3404c13fc0622bc8a56cbc018eb2a5da1230a83a00a17c40300e0b3a9c4d13c0a12ac81304cb00c1b42d95f28c063ab52da04432ef494a13833200982848e74400038692a03b961c4d6a3296fbc44,
    0x28aa7c385b121203a1d00f153b4a1d90406b913c0982109f5a45300dab4a13bf120078aa48d2450001e2adc04c141069220080c459b0062b4c05150dc3c362f01c340b00e6b1a41730000276d30dd7c046e1e86c295b2ad464a0c8184463234d984050955059be531cea4231105874021563cab9a0d013051b5ac2acab7dd05c0e1aa11677c1401e29fc06b92503c125680315a30032b4a05154b2127a010184410028a8eaacd712d1f9229014250b028a8fa05094fce7520901845580260a8a1ecf160046ecf20fe45b14ad80239292fc0232d111ec403] _ i bound
  decide +kernel

private theorem finite_17_4608 (i : ℕ) (bound : i < 512) : IsRepresentable (1341250+289*i) := by
  apply certified_run 1341250 289 512 28 [
    0x13054e5bd246c1ccf41a1cadc3c0184556012d51f008858a104dc6f0de6c7a0d2443400705a101844680dd7c220a56c234a0541a064bccf0738c391e12c6b080e42215074ab36d0435070bc400073592245e49b09884b508184e000015a901304a300f159e165442c0ba0c4d041dc0f013047d1bbacbb01454b101305400a56c12118bc1300ee59a0cfd45b08094020e4a51c00ee58a01ae5530a56c011020c4301c34d20d24423018446d241c40c014556101425931507445079148b0a56c560088598357141d00f156f012d54a1c2743b014257e002e5a7081841e0f88428,
    0x14259d013049400f15290d244230882c6101454e716934b9099d4a317a74060060dab59324c118225380abb42a334c497012d5290f884080c50411330d40f00825a901425600d2444508094181cea40101c341801425a600c159f00b25aa041dc17018453605fc40808afc1d00705a80aac49101305340d24401012d56b00c457601454c700af5aa0a56c3401305960060da801454020130563389e47e15074bc1fed4195bd2400007edaa01c349701305710ce84e008094692df746f0adace60738c7f01ae41e0088597013040a005dda70d2445600c75870678c461cdac6f,
    0x11d3c2a00f151c01455120d2741b0a56c120882c1301ae502012d57301844d61659c080d24489099e4ff0a56c0100c75640678c2601ae47b01c34ad172941f1c3c4a20060da701304b50a56c230e13c26353242b080946200c15ac014250901304c30fb243e01454642b44c1d11a6c140dadc1a0051dab099d4290d2453300495ad3b43c600b8ec161638c3f00c45850f8843740154423daac070f7340d00f14ff1020c7d0882c1f1b9cc99104dc3b0a56c45428e4000a56c011507434099e4351cea42300c15a5275542701454da00c15ab4a444361980d1001844ca0dadc7f,
    0x1ae40d04efc4b11b5c3501ae57b0dadc311c7b42c150740100315b01c9040e1929c3b0d244122ef040b006d5ae0acbc0300075b2113e44300735ad012d54c00c45a220d44000b64c820786c330b64c9d01304c8012d55d00495a707b3c151c694bb01454ae00ee567014543a008ddaf18c0c392e4b41c099e48601844fb00ee5a501ae4271c3f47100855a800025b1182242c0cfd4612b35c1700c754607914080130481004edaf2727c0a0de6c1b0e16ca500c756001844360795c030d24401006d5b001845250dadc6b274045101ae5400891cb20dc8c03169343200495ab,
    0xacbc1a15074340f99c1e080e40b01c354e099e40b150748900ee59301845950dadc28018458a208bc07000a5b50d244341e03cc64a5c4530a56c89013043c00f15a904efc4c0aac429029adb001c357211d3cb42df7405018452701c34ea0a56c670acbc3100c15a700ee5820030db415734361e12c9b0d2749100205b4007359d18c0c0300f151a2c7fc0f1a28c29178f4840bbbc0e21284430e3541e04efc5001304a9018441801425760d2443436d05020d24423370f4a6013040f065ac2d014254b09dc42d012d57f1b06c2500015b315074560d2446715074120b8eca4,
    0xacbc2a004edb8014546100855b30a56c011cea467150741200ee5a300705ae012d58c12c6c25004edb71507445014554c150740100c45b001844e6250ec3b099e4460145558249a42e099e4cb339d44a00c75ab0d24445013051c0dadc35385f4031686c8200855b4012d5a149f040811ec425065ac28013047a11a6cac00315b601c351f0d24401014255000315b5289f44f16544212b35c3c4e3140d041dc0001844aa102fc941c3f4960a56cab0060db51686c171a28c22014550c080e4390e894b007f94fd0b73d7b018453a113e45801454c601ae59701304f10142568,
    0x1305ae13efc1807c2c55018448b113e42d013045f12a8c1d1507478150745608afc2b17e343916fbc2c17a442520d443f17294110786ce40aac4310f99c0b0dd7c2e013043300c15b528f341c0d2441207c2c1f018440d253bc08018459100f15781c7e4060acbce30d24401018455000ee56d00465b401ae4c90a56c67012d54e0a56c231647c7d11e2c0401304a50678c180cfd40a24dec2700ee5b500c15b40d24511014258b013041601c35140f8ac05115350300825b6041dc20041dc3d00f159b01844260a56c781f994093b43c070a56c12041dcc0018450112d5c24,
    0xee57601845840d2451118224f800f151e00315bc0130591160041012a8c7a00ee5ac00c458a15eb4c00a56c0117144070bcac060b37c4f164ac69118bc8817a7402330d42b150744511a6c500e4a40a0142538fb28c49241f40411a6c1e01ae55b01304fd4ccf43f1c274b92b35c5f63734151c27414012d5a20021dbc00495b5177a404205ec1600ee57015eb4250051db835ad41a04c2cdc0d244451677c1300001bc014259b014543501455240d2441200ac5bb00c15ae13fec001c3c46205fc43c005ddb91cdac5b0d24401041dc0c01ae47d541c46400f1559006d5b8] _ i bound
  decide +kernel

private theorem finite_17_5120 (i : ℕ) (bound : i < 512) : IsRepresentable (1489218+289*i) := by
  apply certified_run 1489218 289 512 27 [
    0x284b0c05095928b52050e3540322a681c00c370052b62b01455280284aea050963c33c60f012d54b1b5b82200937028b521d0786d5400c1b7328bd1fca83a0907e74682a0e99a7fb50300982c101845300f0d8948351170a83a00a3f24c3028aa8c947718e7e02211c27513345185406b94b0583e028184560385482a907123c096ad89302c04018eb1c04b507c6f360f01c348301e293a295b08c41c22c8abb48c0188b6c06b91d00a2a54ea1b4182c7182234910d00982bd289f4080284b2c031d570078a088051dbc387885a903f0406e462301c3490,
    0x1a4e96a580115cca9e0281425a831db864009370c0c22848d244ab018eb4c2d1b12c0306df0e04c1714ad824220b240a83a910184593110585403116b052b622a0d4418028a9ea384f040ba9a81013040820418327d6909067420880885ab011bb8236b71cc09824899fbc2f1a488ac03b96dc0022e10f5dc4701dcb1a05150300a12d90d2450040bd8521e5706c5c76428b9dc3c18a0915651d07c71aa150d27480035c88c457b3ac0c227901c3578011bb6203b9650d8363b15074ab1558b4204c167c0a2a1080705b8516885c8fc92d0096aa90dc8cdf,
    0x515b83405096100982d081844830008b8c03116fd6d0214a8b4440231783206110b0063ad101c34c05d1481c727b0000d72150a56c340308b7a70a909c0a129880315c32ef480c379b440556207012d568410c83ab5d931c010ee284efd3733f786420253ec0d72c8c9f04582a0e88a901d17d797a05041dc2715978e2070d2b0e13a15065ac1f49db83228a76ec3e929d1714473028a8cc070d1108106068f5dc541c6a8fa03c555cb0021c8a56c67035c8aa031d6f0bc7a492b35c84676480c22bf02c09829500885b0171d804a51d0dc6922090130468,
    0x188b8a04c12311e5a05002e5c80e178642d1b00c028ee31299c0f025ab4a10771ec7c561f00c7563018eafa70f111c565e8301c34002bd689a2b790100412e10dadc0714ad824ebb51500e1a8535984102a0e9bc83a505c0a2a591c3c40014ad80204c13d12bbe068142558635687a070d15d9b0a088a56cbc030882a2e3b140a83a00865ac2f5f0687c38d501041c21c80c75b8258d82205152700a2a8088094d71a489bc13bf0ec0c22112e4b4182c0080a06b96de127a1524dec7422a6aba06b90fda04a1480c75a803088eb27c10b069224d16fbc6f,
    0x51688da454d2d00e1a9d1507533387889c05150bede920509c7430025ab4c20390de26120480855b8028a9ca70a90300172e511e6428709483c995911c0e1a1d01ae59b23a7864b2b3000e482108a56c3400bbb9201777203c8a0b0d2741017418a419e30c00c22d88ce84000308b0a541d0d0a83a091fae4202bd68ec6eeb00c4ee26881425480386b0cb2770a0096ab49f454302ef480a835107009827c915340b11238145f390f0a15e4f0adac0714ad80222bf14d464a2901454c038788dc267920c0a12d08b8ec17035c91cf4310328b5208b30d470,
    0x33f78d2295b2ac69220901c35b840bd8e4314102c744a08808ddbf1bd387471c74200a2a1880855c80188b6a04c14907c562e899e43780a881a051569073a2191153413028a9ec2771051986a29208bc94028ab1c02bd7300102e69f6bc4763568bc99591508d363e8abb47714ad9123b2111ce75200807edcc117d80402b173032d606a0d449b234d8143db312c0a12b50f5dc1c025ab5a5ca50500a12ad00435cb2f488dc196b0ec0382e10d274b0026090a37233000772e0b657c0f661a82a2b2f261986a24818453b0e53804585501062820280c75a0,
    0x135a8a401c17106922008f5dc277a6c83a5a4d01c0c22288033dcf5de09ca3f1d2d1203a1480f1548a8b689c0611350060ae48795c1f395b8547d155b0078adc915ec3c030891c709d21c0a2a3d00c45a8661a94a59df2208a9a650dbcc17133a80a295b08c52b62b269546b035ca5a03056fc0c222501c342b135a892daed05c57c60b01ae4a82a0e8ac36f31204e3a150d244230284a8a3e67002e1f2310003dcf2a0e88a03b971c4d6a131fed43314ad824051501c042ae101844c8387e82c05156f052b622a89f4e8026095c34912f00a2ac501ae4f3,
    0x992084a03b969c27061f240a4a00049ba4022171c6d6e2e80c15c86b5a80aa27d013faba150a56c67009dba56ef503c0d7255012d5601684822018372d96260f014553b0e5392406b90100982648678c0f2ef4a2a04b55d00982a4960048b028ab5a3723080692200808ddcf0104b9a051513033c63281845130260b1a5acf38145a21913efc1f011bb92541d2f00a2ab4a8c946014ad802b6810100a12c48145438427a8ec05154bc0d72388acbc1c755c86cf3dd4100e1a3081425b02e5286a592b0ec003ae8c9f05281a4899a06111bd26f65681454a3] _ i bound
  decide +kernel

private theorem finite_17_5632 (i : ℕ) (bound : i < 512) : IsRepresentable (1637186+289*i) := by
  apply certified_run 1637186 289 512 28 [
    0x1f5a435014555400c75713b0243824edc820dc8c631ad9ce6115ec5f0d2444500c75ac08afc2528adc570af8c1101454af0d24412160045307b3c09014546c4c7b4293aae4bb385f415005ddd30184479014550b0ade4ce0d2443404efc150f99c171f4549d01ae43c013056a0882c04014241e165447701425ba014256b01304dd0a56c2300c45b90a56c343aae40d01c35a40786c1e01ae4a301c35c559324440de9c360ba0c1417a444d0678c6b241c40901844b00729c312e4b424178f41101455180b8ec090f734140e4a49100c15cb0a56c12012d56c141cc660142573,
    0xf15560a56c78150740101454630b73c212df744f0060dd61cea4230d24566013042701ae56a00435d80dc8da10d244ef1c71cc6164aca433ca40500735cf079142620e940807c2cd10000dd828b442901455931cea4de014548f0bcac5e16004330818499213d56c012d5710b4240c01ae5ae0f7340c16fbc350891c4c0d244450130507014546a04e0c9f0a56c9a099e400018442a01425d30b4244a099d40f362b43215eb44315eb45d013051f0a56c450891c2701844c501844c72c70c0d23d3c0400f15960dc8c4b0f8840200c45c0018457d2c9dc731507401018456b,
    0x19fbd9a102fc1b0786c750e13c070adac2121e1c8000705d20b8ec84014540e014256c1cea41200ee5a02ef041600ee5d41f4542901c3470005ddda01ae45f1cea4012673c0c11a6c41240741f00c757a1ce7453161542e01c34cc1f4540200855d80d2444500f15c701425720882c24018448600c45cf00075da00c45b801305d50d2740c00c759101844e8012d59500c45af1020c8e01c34c308bec3201455b41c80c3d0e354981638c49150754400885b224dec0700705ce01844d708bec0d34094003aae46563734070aac40d014548001425ae00735bc21284410051dd4,
    0x1507456178f4071507412012d5d0159d4253fc740f006d5d97f5745800ac5dd014551f1507401070bc27251dc2100f15840a56ccd1980c1400f155d2400c5800f1552161542b0e3540619fbc930b37d1600c45cb1f4540e248844c018442115eb40b104dcc10a56c230f8842917e3428080e41e01844ec2c70c051e03c0c593243e01844af24074722f4449801ae4fd17e345417144621c71c272d6142d00075dc013052100f15b000f15b50f8ac2b0de9c6501305730a56c120de540b01ae58226564d30a56c893aed41701454d90dd7c3c01ae53d1507434013059220d4438,
    0x80e42d11a6c081c2741900705e000ee5cd1507434150741201454e30d2745501425d7241f50134304a0014550e00f1597150740100045e03648c3a00c759c0d24412079144f01844e51c2a43f11924aa00c45db4a0540633a045c01305d21cbd41801304ce00c45b416fbc6601ae57301425d50bbbc1b11684320fb24700aac43a002e5df1f6f4222b35c1f0f6cc4a01c350f01425711507423006d5de013058f7f574712f0541000b25dd0dadc5b0a56cde0a56c67330d4860fc74af1b9cc5d01304b00145545115ec8b0ce844100495db00af5dd01c34bf0795c1d01425b3,
    0x1ae41623f243f0dd7c05008ddd70033de244c248f00c75c981e2400119240e0678c1b0f5dc4e01455b8005dde101ae4cf0184471012d59315eb41e104dc0818cfc7e20d446307e743500885cf406942a041dc5f00205e201c34fc00ee5b2669445800885c51f5a42f0ce843a23cb46300c45d60a56cab01ae40901c349b00c75ae250ec501c904410acbc7f593245d00855df00f15ba0130553635e53d18c0c30014256223f240b00885bd2e0c40c2d6146200c15d80f7342d00465dc26564ca00885e0170ac1a0b424030b8ec150d2442300ee5de177a40c01304f2065ac24,
    0x18453d014549401455d1113e4c8041dc8201454fc177a459080e4430aac46115eb48c163f40a04e0c2700ee5be1020c70002f5e501845400aac4320bbbca80003de50abb46f0de9c22115ec0000c75ba1cea4ab7015426240fc3b19fbc0528bfd3c0060de235b040f0d244890ddac0f0ce8415141cc0b36bb43a0dbcc2c014247d0cfd41f0d244120b64cdf01c340d384a43c065ac2e00115e40ba0c62012d5df0d244010184430041dcb901ae59f008ddd531ea43b0dd7ce2005dde30cfd4620051ddf00c75ad00f15940c50496002e5e34c7b40e01844f408afc2d0891c74,
    0x105ccf90b8ec3801845121953c570d2740e0a56c2326564512713420170ac19014555c54704410738c07012d5ce01c35dc240742200f158300f156d00315e7178f48a099e44f204fc320a56d000f7341133b24e801c357d008dddb00855d201ae53b0a56c1200435e7115345a099e44c014258d1c274cc00f15e20e354280060de10cfd42f0aac4350e13c0f07b3c5a018456c00ee5a10130513116845542a5c50006d5e20639c342008406169353401c34e201304f32736c320ce841c245e40901454fb0a56daa01c352f00855d91980c370dc8c2128b45af00825e100705e3] _ i bound
  decide +kernel

private theorem finite_17_6144 (i : ℕ) (bound : i < 512) : IsRepresentable (1785154+289*i) := by
  apply certified_run 1785154 289 512 27 [
    0x1dcb4a63031ac0e1a9881454d30308a7c021577044160b11ec4000284b0a061113c0c22b88e04c7714ad82499cf0cd2442190e354100fce8cc99ad1100022f513efc3c0001bd4061113109420480f15700308a9cd66109071aa08812d5c02bd68cc63b70004d6a0f0795c2f018eb6a901d1f08f3210a3f246b5ac282c40bf0cee14a0d00735d8025aafa71c712055da26cbf9c34101c86a070d49c59be26e35e4082ef484a070d63c096ac884e0c1c01e2b0c34912f06922cc8729c3f5d1498a7d150dc0382ed01c3543030893a9003080f01e269615470,
    0x2c0098a392913194bec2818446b15bc82cdc3d091c2526d1980c640386aac466b2200a2a9501c359b16c9844295b08c69220900c75a35de090a04b563c0e1ab50b4248f5e8894a3dcd23c024af518edc6401e2b4c031d73cb1fa5d0d244232a0e99a295b400de4e3e802f5ec0260b8a04c1531778278814258303089ea408304ce7520900c75d3802a84a7d691b052b622adf442b14ad802196b10c0412f501ae568516880a68a302c0a12c9205ecb70188b8c00bd7ac0c223d18edcd4427a95c03c577069220081c34f0654d8a4277101cb7de1b119ac0f,
    0x1a4888a541d3bce7524d38dd4300164bdc7d151900d722115074232ce987404c145c5dde029654428030889c031d77c69220080c45e3030887c34910d0e752090145540008cbda911903052b66680735db27df87299ad05c0d72a897144000158bdc271d07ca83a090a56d44962684a04c15d055623311a6c1c1a489bc0515590a83a008a56c3400e6bacca9b06182ee0280855eb02609dc138324c0d720100855db22bd8d434913bd02f61a80495e315588d206113dc0d72990aac41c30448aa72f503c457e37008ddec1ee6a7c04c135d479a309686c74,
    0x1c6a9ac01c17bc82e6028aac42f10129d2907105c0442f0ac7fc1f01dcb6a02377a03cae07340949b488c82c943b38cbbd2190b8ec04025ab0c40bf1a020ee5f065ac172bd68fa73a90d052b62b0dd7c2f0fce81a3d7706000caf880315f00110bcc1ecf00ce13a41018441b0022be23ec901c0d72ed290840b41179c2cc352700a2a850b37d340284b3c031d65dc25271177a4000e5394200c37c0096ae101455131ee684acb1302052b62280195f0035c9daf3dd0bc3f3a1d2f2f43347c58141ce30ae00aa8d00855e81d9085c070d271810e031c7b410,
    0xfce80a26b514194be8a8d24423035c90a277109c0a2a74c4d74138a2c86c94ef36c0382f53ef4c4c7669944051567c4cea1c902fca479ee96b0a390300d72a4814257b03088ba01837c0b2a28920e9430011bbd2051537c6922090130528035c97c00937cd63864b115ec242b3a80c67ef1600442e9389e41b0e53a63130901c0382f901c3510117d892051533c0d722c964ac172a0e88a0237780ca9e0684e0c3f028a9ba33f51f00772e11fed43b00a3be222bf0cc0412f8808ddef028aa6a99cf1a17a22650d244780260b3a999310c0e1a7cc264408,
    0x35c94a55cd110448e2f1980c6c025abac660304c096ac9080e4200092bec40bf061986a0d1507533232491a01837cc0d727128c944b1a488ac90031ec02eefa9728c2c1f33922907d030078ab535d744047e482a34913bcacea113b0240339d48ac20610205cee16805ddf401dcbda811d0fc27061a80495f3038689c01cd7d0a83a4d1299c14038689a9993160063ae10b73c270284b7a91191b102f63301455f0c6bc86c295b1e08c5e32b2c4c07209b822a4a318cd0563eb648cc4035caeab5d933009825c9971cc7673a82a04b571073a205080e448,
    0x56e3854061175cbc7a6881ae5c314ad80234912f0b3be630d2447815bc86aecd302c6922090a56c670104bec384f00d45fe4680f1593d48a86c1ca702c6922008e205b0035cb3a3e2b101335a0493efc140308a8a04b57b0fad2388184548377584220611ec078ad101844c00cf18124a6712db5da213021c07038691c06b951d8d5a0884e0c7f1a4888a061171ca83a4d3430403028a95b01bd07c3d9e130a56d4425518d203b975c0d72a900825f31310a6a4a6730c7e3a3c80f1580feae93c070d6d00982993aae40b00e0bec47990300d72492b35cb4,
    0x425080a3dcd0100d727ca0e940b385484a2dcf50c277e1301305f0377585527c11700d725480735fb0284bcaacd70cc028efb00ee5e86ae285c04c1570018afd12d5c0c1a48bba22bf1406d6e3e9c5147b038683a73a90d12bbe07012d5b82b6481ab2b308201522087e7413992085a22bf1a052b66f01844d81a488ac295b08c0d72a5013058b5ac290b291109cdce60735d745b0260a1c03b97de589a050b8ec0f20418520611070bbd2348d2442303869fa02377c00a12f8a8bfc44d11295cdc3d1dc0c221d11d3c271030814349119c6ebe4b1cea423] _ i bound
  decide +kernel

private theorem finite_17_6656 (i : ℕ) (bound : i < 512) : IsRepresentable (1933122+289*i) := by
  apply certified_run 1933122 289 512 31 [
    0x284b5a001257dc055626e801ae5e000110bfa18d793d0052b66680d24423001e2baa0a27d09c0024afd017a4440014ad802083a5170059bece80de6c3f02e2880a0061143000982a5011ec45006bae9ac0808b28000a2abc83b0247000284b8a0061111000a12fc81f4544b0480e89a003c561c0028efe80e4a40b07b7383407e6503c1476677012c6c270035caac013bf2cc0692200801845b300260b6a03e2b16c07aee0a800f157301ee68ec0e17d27008dae4301507500014ad91207eb929000a2af5015074780025ab9a005156dc039c60300b64c0401d1284a0051563c00772f10013056000fce86c0061177c0a83a00809c7403,
    0x1baf81416ef50900063ad900acbd0c06ab883c000c38000a83a00800705fb01a48aaa002c97fc0d7be3a8018448001f1082c0061115c03c366b018c0c0f0030897a033a10bc00d72e480b4242f0028aa1a002bd7fc1456e03044d7438038e3894006113900bbd2088160044302c008ba013bf20000c22308007edff019d087c002b17fc0e13a108080955402bd682c07daf0000e67a85016544d000188bfc070f13b003c366280060dfc0035c9cc0295b08c056d663001c35580234e8da0a27d1b0157b60700891c1c033f78a401f9d05c0039afc82695400009df9540541d0d000186ff023cb43b0173b982022bf00c00622f100d24500,
    0x2a0e8ac002377ec0a83a0901cea42302bd685c0196b04004d6a2700f8ac04014ad934004b57d000a2ac08541c41b0035ca8c073a919c06f2a328389e4800488c90a09071210259ea0d008afc07000e0bea00509710055622700a56cef022bd81402e3b2200044300801845eb00386a8a002157bc08c9261001ae5c003eb498c02d0904000d7289021284c301597a020d9d700c06ebe1b00e89420027fd832070fd030069224480f5dcc701a4888a0bbc111c0e34a3081c3c403014ad934063b726c0692209000c460000188bbc0e2254bc0e75244800c45f0003089aa0541d2f006922008013056b038e38a2005154fc0a83a0903ac343b,
    0x1a4888a0385b16003d9e0703598400014ad8020541d0d008af6068163f40b02ef487a000c5810052b66f00af8c97000c1c04004c16bc052b62b00ade4180166f892020e101c00d724c80d244230035c85c006117bc00982b08178f4eb04dd282a0051577011e5ad8801455230035c95a073a90d006922888099e4b7015bc88c09aa90f03faba1480ec8410032a7884002377cc1d57205000f15f8033f7854004c14fc094ce07015074230a838a5a0295b4cc00e1a1481c2a41300284b2a0379b0200021b010104dc270166f862034910d0163861e801c34c80038687a0061169c071aa19023cb410009c18e40599720c0c1123080145520,
    0x18a08a20061109007aee0281299c47058e1822004c1770069220083657c5f00092bfa0454d01c0a83a0900024e070028aaba0408318000c22988402a41302a0e88a004b571c0a83a00801c3430014ad824004c143000a12e1000f158b009df874038d50fc00a12e082e4b428014ad8020070d5fc0024b0100d2447800182bfa026750dc041c2dc80ade4b3015bc8aa006b96f0200aa0d00d24500039d488a0acd70600046eff0102fc0c00308a1a034910d01986a40801845a300f679740379504000a2a8c81fed45b0395b8640a42117000e1a1882970c24041fc86a101bd1f00d0566700b64c57014ad8240070d4b006d6e23001425c3,
    0xbbc12001cd7f00078af900dbcc57014ad824003b981c00442f881507500001dcb9c004c1650106a20c81507478014ad8020709d0101d76a1080dbcc4f0018ebec02d091400de4e028008ddf7003868fc09aa917c00982c500a56c3400061c1201e1b36c1207eaf01cea42300284c0a0061127000d728c8007060800284bea02cdf3a000442f501af7c5701030812006111fc13ca2210339d40800cf18940061139c06ebe32800f15f303ede86c101512fc041c278836bb46000092c0c207890700078b008013052b003868bc00237800182762e801c35f00209b872026750b00e752008018455300e718220295b08c00a2a6900a56c34,
    0x173b85405ca33e00b0aa0c8014259807b73902066030400bc7a2100a56c3402bd68da0070d7b013ca22c807e7488038f680d5669f00c00d726c820e944b0166f8d402b6b0ac00c222102727c1706c91864001b581c0a0e60e8007060b000bbc14004c177c00a12f08099e47f0030881c02b2f1000024b0080795c24001dcbec0009382c00a12d900e8941301ebb88401e5710c00c22dd03aae490056c58320349119c00d72a080f73408075869ac0023780c0023304800826080346f874080c905007e3a48800f15cb000dac0c070f10700060b00818edd54000e6c0a02c1f12c0e752448594741300fce85a03b21350069224d032c4c94,
    0x284b4a0070d1500e38e270002f60f001dcc1a006b92900b1fa188178f43005be880a0a2d10dc00e1a39001c35eb014ad8240541d5100028f06800f15db00104c1a0018382c00e1a35001845fb014ad8020384f04c11f160680d244230035c8da0061127c0024b0481ce745800cf18441146f0000a83a0081c2a41b076698740031179005b9e3700abcdc70018eb8c03f1d2dc07aee43001c34d00035c85a022bf0ec039c65f00033e0c01741904055cd01000982f902400c3f033f78b2001478200042afd0115347000032c1a0070d11c0692200820d441b00284b6a0541d19c0008b0680b4240400260a9c0943b080101160682407413] _ i bound
  decide +kernel

private theorem finite_17_7168 (i : ℕ) (bound : i < 479) : IsRepresentable (2081090+289*i) := by
  apply certified_run 2081090 289 479 27 [
    0x3eb489a541d19c096aed0b07c17758685c06b957c3d9e06b36141342509da061153c7aee8a80af610035c80a70fd37052b62b0d244231795814f3dd09c3cae529659c470260afa03117dc96ae1b00ac610384e87c541d0d0a83a0901ae450232484a13bf00d027e0b115ec442f4e86c061165c0d72050e16c07138e81c070d61c69220901c346b035c94c014782cbc7a2c98224b818a09947e65230078ae481ae44bb2e280a2cdf02c67421c92a8c1c025abaa469b0000c222c808260b6b308ba384f260096afc95eb418035c9fc0611790078ae89507423,
    0x6b5a9aa3e67021479a2928c9400009dc2406b94fc394e6320d44087b55a3203b97b00c2268978f413028ab6ce17d1704cf21f07b3c4419d083a00bd84cc1121c99fbc0c028abec004b84cb002209153410018ec1a37233ec0982e49f45403035ca1a2ab106c4ee2709cea4231f648aa2b7909c021b0901305302a0e88a2cdf0000982a1008de0f664493dfd5d0100a2a75340940b0188bec06113f07aee0e81305f3005ec2401c183c826e2f00c45f801e2c0cca5f0cc0e1a5d541c48028578f2ad8b46003070723f24101a4888a070d3500e1a9c80b2610,
    0x110bec3db30600772fd1f89c4c035cbfc903f04ce6d63e8085613258d8542ab100e4f8204a69549b513e8ec682b0800c22e081c35d80284c1a3d770e00982c0b021c1c018ebca02098511f92048acbcd401dcbbc070d7508c920888bec37205f84237a70c069220080c1613950c81c3e672e056f204ae8a46801e2bdab68109ca83a4481c35ab2a0e88a592b0a18f52290b07c2714ad8245e3d0106f36030de9cc40e1783203c581c0d72089638c3714ad80206111dd6b0a60c5164301a488ac0011851b2aa150000e1448b691c592b2808a9a0d2032413,
    0x39d48acdbe92bc0d72e88a56c67517f8e4061163c7d9214a0fe41016c9874a33b061d5724895074ab2ca880a22fb0400c22ac80c75eb2d0d8342e3b06c4cf22eaeb44400104c2c04c15f00c229cc264403516883a00c585c046f07178f46b2f1e81aa2d11503cae16dbfc4101558822271d170b1fa35545b400035c8dc010d85d1e5a10acacc9f028ac0a02158104cea2081ae4d3a83886c466b1cc94ce4681c34a81a488ac06115500d721ca0e94382e6f86210772438152688085608166f8342e7702040c21689dc41b2bd683a070d0dcc606fb0184603,
    0xcf18f21c2f02ce75200812d5f8171d882018384cb94a150e74438018ebbc26b51000d72b08729c1c49db8e473a92f16b0a4881455980067c322ab114ce38e072736c5c0022c3420e115055da1701c34e8010ac1a7d150bcb8a265245e403c73a81c06b92b05cee1b687446b52ff832349d09c69224495075002bd680c070d3b0077308af2f40343a58b2cc8901d223228808de070260c1c31410ecc11231289f4430007c3220256cdaae21d01ae5b314ad8243ec9011479a5d01c35a3652f87206b9630024b0901305d801dcbea2ab112076420c80ee5f8,
    0x28aa5a457b0ac0982c880ee60814ad8023dcd1706922009677c0423cc84c070d1907252109f5a408234d8442ab10a00d72312b62c2f0308b5a2b6b263a5822495074ab31818a4c0c314c692288802061c1b7983406113fc457e07008de0ca8e085af3dd1d00e1a90bcf7403038699c699312c6922091ce74208a2c88c3d7718c7c56132eb445b1ebb854023782c6922008060e170308bca73a919c036b0c802e61b71ba94c196b0e039c63280c76081d128fc04c14dca83a008a56c340067c34911907ce7520900c75e8025ac0aeab94bc3e16369638c64,
    0x188c0c06b961d203a348f8840b27fd92200b987c046f0b36bb4eb035c95c1ce332c046f0a977a4330110c3c5801130f0960301845b800dac3a1ce32a1d9a60a81845c3652f8c434912f004430d15074ab03869fc031d790b94a408060e1c0188c1c9d550fdb2aa3881844a3030891a780f0208d36474a2f4030008c3c295b08ce7520901455588a2c8aa541d510096b0901ae54816c98c2051559c0a2ad10678c64a8388ca01c1850e13a1c807061b0086c3a99592721322089bbac1f010ac2c314140c52b6aa81844330308bac01cd85ce13a049f45453,
    0x3c5870c76e2720d445b2ef4a0a061147c277e0681845e014ad934206100fd20a28a3cb4e384c881a031181c0d727480ee5f015bc85a05096b0277e8a81c341b14ad80206117f040c23701ae58b5bee8aa03b9811b7d20d1f994280308b6c592b1cc7252248a56c34] _ i bound
  decide +kernel

/-- Every integer above 9314 congruent to 1 modulo 289 is represented. -/
theorem class_289 (n : ℕ) (large : 9314<n) (cl : n%289=1) : IsRepresentable n := by
  by_cases tail : 2219520 ≤ n
  · apply square_divisor_tail n 17 4 (by decide) (by decide) (by decide) tail
    change 289 ∣ 120*n+169
    omega
  have low : 9538 ≤ n := by omega
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' low).mp (show 9538 ≡ n [MOD 289] by change 1=n%289; exact cl.symm)
  have eq : n=9538+289*i := by omega
  have last : i < 7647 := by omega
  by_cases h3584 : i < 3584
  · by_cases h1536 : i < 1536
    · by_cases h512 : i < 512
      · have h := finite_17_0 (i-0) (by omega)
        rwa [show 9538+289*(i-0)=n by omega] at h
      · by_cases h1024 : i < 1024
        · have h := finite_17_512 (i-512) (by omega)
          rwa [show 157506+289*(i-512)=n by omega] at h
        · have h := finite_17_1024 (i-1024) (by omega)
          rwa [show 305474+289*(i-1024)=n by omega] at h
    · by_cases h2560 : i < 2560
      · by_cases h2048 : i < 2048
        · have h := finite_17_1536 (i-1536) (by omega)
          rwa [show 453442+289*(i-1536)=n by omega] at h
        · have h := finite_17_2048 (i-2048) (by omega)
          rwa [show 601410+289*(i-2048)=n by omega] at h
      · by_cases h3072 : i < 3072
        · have h := finite_17_2560 (i-2560) (by omega)
          rwa [show 749378+289*(i-2560)=n by omega] at h
        · have h := finite_17_3072 (i-3072) (by omega)
          rwa [show 897346+289*(i-3072)=n by omega] at h
  · by_cases h5632 : i < 5632
    · by_cases h4608 : i < 4608
      · by_cases h4096 : i < 4096
        · have h := finite_17_3584 (i-3584) (by omega)
          rwa [show 1045314+289*(i-3584)=n by omega] at h
        · have h := finite_17_4096 (i-4096) (by omega)
          rwa [show 1193282+289*(i-4096)=n by omega] at h
      · by_cases h5120 : i < 5120
        · have h := finite_17_4608 (i-4608) (by omega)
          rwa [show 1341250+289*(i-4608)=n by omega] at h
        · have h := finite_17_5120 (i-5120) (by omega)
          rwa [show 1489218+289*(i-5120)=n by omega] at h
    · by_cases h6656 : i < 6656
      · by_cases h6144 : i < 6144
        · have h := finite_17_5632 (i-5632) (by omega)
          rwa [show 1637186+289*(i-5632)=n by omega] at h
        · have h := finite_17_6144 (i-6144) (by omega)
          rwa [show 1785154+289*(i-6144)=n by omega] at h
      · by_cases h7168 : i < 7168
        · have h := finite_17_6656 (i-6656) (by omega)
          rwa [show 1933122+289*(i-6656)=n by omega] at h
        · have h := finite_17_7168 (i-7168) (by omega)
          rwa [show 2081090+289*(i-7168)=n by omega] at h

private theorem finite_19_0 (i : ℕ) (bound : i < 512) : IsRepresentable (9532+361*i) := by
  apply certified_run 9532 361 512 28 [
    0x6d401070bc0f00c443503d5c1b00494090051c370c91416000743f00704020082413007ec190073417007340a773f40f00c1435007ec00123b40e00ac4200030c3a01a640300824020070413008240602acc2b00c74220020437008541d00044370441c1d04ee40f06edc220e2040f00b24020024c2f02b4412008541400c442200af4030003c321bfcc0b033b4150051c0405de40100c740f03e1c050070428004941e0033c0300c142206edc0f00464050024c18000a42a025bc17002042900c440f011f40e0049413009842104b3c0b00464190046418006d40e0117c1b,
    0xaf44a1af641c01a7c2a00314470003c5500c744804e0c0200af40704b3c0600314500060c0900ac42400ee411033741000ac44e05de40b0449425007ec2f00204510051c4b004ec4e005dc47012d425004642400ee4320003c4f000744e007042f02b440d00c14480049405005dc40025bc06004640b00ac40d0012c4b062ac0e00494280333c0a008242f05ed40e00464030e20435034c41f00000490441c24004640d012d40c007ec3d008242b00af43600b242f0011446007341b00c7435004941f034c4120c9140b0073416002e43c01c440d0004443007ec02011f438,
    0x2f465034c420054743d00b240c04b3c0e00c745b007341e007ec33007040a00ee41800ac44d00af434014542a04c640b004645e014243f034c4110073413007042d006d45f004941900494031b7d4290678c00078240e0085453007042500b243c0051c5500c145b01a7c210060c4300ee4010030c5403e4c0904b3c2b00af42a006d43b0085446054742702c344e006d42b8709c120060c281714422784d40f062ac3201454070051c46004643b054740d007040c004345911534280046445004942c09734010738c0f6a10402007040400ee4120006c57004642e0033c50,
    0x80943e080e40300c446e008544f05de40600af420045841a04b3c00007ec3600ac4280809402008842f0070419007041800c146e007341f00854420b73c0f0002471008245400af41100734580648c42148942c0085449004944b0070456004941c00734120142453033b46a16004240a38c2d034a4270049415007045c004944900af400099e409007ec5300ac4090000c6c00b242500704270dc8c3e04b3c07008844e0547414007346100ee4300060c390873c58003145a014243b006d45e013043f0088402007ec5f00af445007ec5800734010051c4c00b240e0060c63,
    0x3e4c06018445801c441104494230051c750795c47003147d008540403e1c06012d4200198c79004ec7b0dadc450051c6c004347e01ae42c0145449178f41800af426007ec1b034a43d0070450008545e0060c53012d4110051c6f007347501a7c680049422000a47b0046465029ac00ad1a40907d24080809411008542407e44590024c770639c21148942f004646a097341b004944d0049404007043900af40b0973416004940f00704620e4a45b00b246601c440300af431e24dc3c01ae405006d46700ac4390060c540004476008246c05de44d00824580b73c22062ac50,
    0xee45a00734380088425007ec6b0b7fc05054742800854451c2a417008843101c441700c1435430a4130051c8501c340800ee43d00af43c0043489004948800854750024c8800b24520809404014242603ffc1000c748100af450177a446008840c00854020279c07008542d062ac2008bec160002487000a4860051c7800c44810046480113e40d0882c3304a4c4d04db440007ec3a099d41400464790145403008dc81576140400c1481014240b07d244600af45400af4620070470003147e0003c830019482008840000af43e01c34340b37c6e1c2a43b0adac5200c140f,
    0x88401008dc9401c443100b244f006d48a1f45420064bc7104efc03034a415013047001c341e0a29c2b62ea45d0c914030004495012d44f04c2c06005dc8f0359411034c40f1f4541101c341307e44150de541b004947900ac4000051c8a00024930dd7c150b7fc2c00b24760030c900070489007ec74005dc8a0dadc1800c142200734000b7fc11161541f00704720021c8f01c343d007046f01c3429003148b035940a008542f0a29c060adac24003148600704670033c8e00884500bbbc0100c140f099d41a0f5dc34004647e007342c008542200af47b02c343900b2467,
    0x62ac1d03e4c2f0082496008248f0678c0e007047b0882c020acbc1000f1439062ac1400ac48e004949c00ee42900854730acbc72007342f113e40a0088430000a49e035940300704990449444001949d00af40f00b2492012d42b0cfa4360051c88014240a007344b00824860cfd4070088472012d4230c9142e01a7c7b00f147102c3424004947e00854770a0bc26007041b045840100c7494007ec9500ee408008846d04f04570024c96014244001ae475006d48c00f14610073433012d40e00c44940786c16004648313efc1913efc18007340200b2473012d40600ee45f] _ i bound
  decide +kernel

private theorem finite_19_512 (i : ℕ) (bound : i < 512) : IsRepresentable (194364+361*i) := by
  apply certified_run 194364 361 512 30 [
    0x2b126404a4c1400611058064bc3b000052a800ac48b002bd01800c14a70116103804c6463005090f8007341c0051502407e743b01e1b08408bec00000cf298012d428001cd054008842c002c9028029ac97003050d41c2741f025cd108007342303db306400c440f0220b03800824a0007111a80786c100022108801c3433006111940ba0c48002bd108008848300f8718400b2454002c912804c2c34002bd25800074a400f571380009ca4001cd0380073404004b5024006d49807d69058007ec880e4cf01404c2c0702b2f084007348f004b51e40085478002210140458430006111a40184480001252740142427,
    0x3b91a80a56c1400215218014241c026210a8065ac4c00f9310401304572e4a9038045840c00509054029ac28000cf2b801ae4900014728800af49702af317400434b0003b90340145454001252a8018448802e8308815eb42c0061100400ac49301fe50141299c1802e830d40142420002152980085487ac3fd16400af42b000652b800af447001c120800824ab002c90140988407003c526400f148000a6b02400af43f005090440145428de057168007348c0013b29800ee493012cf0a4007ec78002212880678c1c004c121400b2427003c51e80060ca40069f26400c44a709959004018441b057ad0140142467,
    0x1fb25800704b802af30240abcc38002b12c800ee400059670c400f14640379b0b40a29c240271d09400b240f0295b1380adac370022107801304a4003110880ca6430003b90f8099e46000fff11400f1420002151d82407457001b52a80088413001832a407c2c2b005150640088403002151f401424040050926477c64a7002c921400314b4003c504400c145b033e90b420fe42f002092c801844300070d15800af4ac000932d4014249b002c90f4064bc8000183274008844302d09044104dc0b000032d405fc4440069f24800b244c002212c40b64c94044f90f400ee4240282f15405de434003c51f800b242c,
    0x2c90a80abb43c003b90580ba0c5b0469b014149e4130375f04800b248c0010d3041573418003b90740882c5801f9126400ee483000c52f800f149c003b91c4178f470002bd1f800ee414003b90c4012d47b018e70441192407001772f41c71c04002210f4007ec98002092e400494b8002c9258012d44403b2108800f144b019e302800b2407003c52c401ae450017b50a409dc46c001cd1c4240742b0022105400f145f000872f8078244f003110d40088467003112e80ba0c0f002210b80ec840f0262104400c445b005090b40786c63002c90881299c7f002372e800ee4af003052e800494b0002bd238102fc00,
    0x469b1d800b24000009332400434c70381f1780639cbc003b9274007ecb004ffb13401454a3020e10540ba0c480b1b123400b246002be304400494af0151d0e4012d4b0001fb2a81f5a4270196b13800af470002c911404c2c20019d7034008dc9403b210d4007347c0271d0e411a6c2c045b704813fec03001c12840ba0c0f01e090c40aac4030031d08800b247b0130b0440ce8404001fb2b40130483001c12980279c1b01f49128012d4580457b0080bbbc53003b92080873c3f001cd1f40088464046490a804e0c1700147308013049f002bd2240dd7c1f05279078099e413002bd12400ee41b000c33080051cc3,
    0x18e7134064bc74020610c40b9dc0b004b530400af4c0001c13380030cd000fc30d800f1438002c90b8008845701fe50c800ee4b8002b12f4064bc93002c90c423f24180010d338007eccb004b5288012d43800311334013046f045a11040678c2f070f1018005dccb00311088064bcbc001c1314062ac13002373340e07c04005091d800434cc0262106800af473003b90d80988417013bf1180ce843305c2b06800ee4c7006b9168170ac170220b00400ee4b4010771f41c51413001fb32800734bc003c530400b2403001fb30419fbc2002ab10b800314c8000c3328007349c0119d0b42407410033a10b400704a4,
    0x70a914403ffc2f00f873280030cd801f9d00800ee4d30a2d10b4aea94a40051500400c4448001cd2d80b9dc58059df03800af4803893700400af49c03245128012d440006b907808bec0b02e3b0b80051cd705e9101412d5c300b8310a801ae420006b91780ec840f08fc916401ae413018ab20400b24bc002bd2a400f14c00018332803f0c88000c53480838408004c111800ee484006b90440ba0c0f0709d0b4266b4440220b0940145493001cd278007ecb3019e31d8007eccf01f9d0f400c440f002212840145443013c1258012d4bf03723034005dccf003110d400734c400215324054742300093344012d43f,
    0x2ab107800af490002c907400ee407002211a4008848002e3b0c413efc30001773740b07c04002b137800b2414003c506400f141802e3b28400314dc003112040ba0c94002c92d4065ac0b03d770140786c27001c135405ed41b00093374014543001fe5074018441f017b505800af4b00130b0040ca6427006b928403ffc04004b523400af4d7033a10c407c2c1703b210d401454370061104800ee4b304a67264012d4570907d0a40021cdc006111f80060cd0002212c800194db0017736803594600349d0840a0bc0704fbf0040b8ec0000215308041dc34017b500800ee4740010d3640f99c57003110d400854ac] _ i bound
  decide +kernel

private theorem finite_19_1024 (i : ℕ) (bound : i < 512) : IsRepresentable (379196+361*i) := by
  apply certified_run 379196 361 512 31 [
    0x2608f403813190022c20881638c0b017418dc000c339c0457e08800b24dc001049c2003b9140009822a800704e40025a80402eef01c089f20a801424770159781a026b511c044160d0099d407000499ca004b52000036a72807b3c100028495404fbf13c00a122e800b2474000019ca072410cc045f601000b247f001dc8540070d08c007722a811ec4570301a804070a910c005923a818edc00001e29b20014737c003f66c85255473013f980a002212c007b9a0680ec840f0168483c002bd280041c25280aac4a3000679bc002bd0cc00e1a07000b246400cb584c0030538005c8e5d000b249f01f8e894006b922c0009670809ad418,
    0x26096208fc902c007725300882c4b001e29b407d151c00098203003d5c1002c7188c004b536c006221a803ffc28001dc88402af30b000e1a12800b245703920852018ab19000a120f000194ec017778aa01e450100cfde0080cfa41f4a1618cc0220b23c0bbd217000464e7001109d20050904cfe736108012d42f00110952025cd24c031ce2c800f144f000869d40014739c0096a5f001c340c0015e9b4003c528001aca01003f0c9b00188844002b136000442430012d41f000679cc002213204741e1d004584200157980a020391000439e090014548c00260904002c93000018a730014247c0025a82403dcd1ac0039a06800c440f,
    0x308862001253c00044267019fbc180174186a0911908c0041277000ee487001e29d20130b07c081061c80ba0c5b01d90844002bd36c0059273001c3497000929d4002bd3200038272800884cc0253384a003c522c02616090149e4a40194c87408fc900c0078a56800854dc00260854004c12cc01f862900ec840f012e6822004c10ac0042a630013047700308904004c130005d06110099e408007c982c003b92c008b420680184487001dc8c404a6703016b0a3f00b8ec230253383a000053c0094ce1c80ec8494002848b402e3b0b001eae10816fbc930098c9a2006b910c0259e04800ee444007e184a004b52ac005626e80130407,
    0x25a9240070d22c005922e8149e48f01d90844004b53600077273000854f40390181a004c1320005922f000c440f15c4c86c0022110003d9e01000f148c00fa483201f49060006221a801424070053596a003b908c02f6a0480145427002849120013b3d0004127b000884ec019ca80200fc315c11f920e8002f4f8038e38da0050932c004425f00dc8c4b03902942000c33dc0b1c610823f2414001dc9c40031d3cc0077207000b2437001e28a20051514011f9217011b8c40001e28b20199b07c0003a7b0064bc280028a814003113cc0057a5b01638c10001049d4006b932c0057a770330d40c020b980a003b93ac005926f0008dcf3,
    0x3088420192f0100259e1d001ae43c0011082209a550a00096a1b009dc42c000fd9da0070d06c0024a7f000b241f0138e8b40a27d0e000e1a0b00acbc00001589d200611040132b23a809dc444001dc9f4003c51800036a7a800734f400164824005150ec003f6750054743f001649b40372307000c2203020d445c001049f4032450600096a2b003e4c4b0025a9d4070fd14c000ca7e800f1457001dc95405bef010005921b000854d40038693402af303004ee202800c449400284854002c90202402a610000a4fc00110804004c12200030678805ed428001648d4005092a001ffe14800734f70015e9a4004b93d00057a42800f149f,
    0x1888440000941c033ae0d004e0c2b000929f2005153e008d3a23000af4fc002609b4000934100ca9e1500639c08000929e2020e106c02a3a028097343402c008420061132c00a2a47001454570145388a02af30dc0002282815eb4a4003869940262106000d723280873c280117d8ea002bd1400565e18800884e7000e0a02058010400028e7d000ee4ef00164922003111200078a3e800f14040025a8e40375f11003c1201009ad41302df780a0654f01c03246390012d45c001ab9fa03b2112000a124a80051cf8001dc944001fb39c04e3a0680b91ce002f9c852006110ac0439e0480b42430000679fc01f9d00c0010e80812d5c33,
    0xc19fa033950a019cea0a8014241401b7981c000cf43016bb2130014241f0345188c006112c007d923b00021d0b00164954084f504c05d061100b73cf303902802012cf0900018685000704f400284824071a51ac08e9e18800ee4ff00f8586c0282f0fc03e1665000825040005ca1207d151e00098262809fcc200025a8840b5d902c0063a830148946c0025a8f40070d3435ad5a0f015734140096781a028e3350005627a808384970035c944071a52000059223001844cf00c9184c0262110002ef25881c81447000fda0a003c524c05d06110177a40400284944021cf17c005927287e12c03001e2942004c128c0078a168007ecf0,
    0x1109d40469d08c07aee0c800c740f0015e9d2026b50fc00772468018448f038f68c204fbf0fc090b20e8014249700086a22004c11ac0042a770054740c0025a94203e2b010007725e80809403001e29c407f6112c08d3a070080946800308992000b94400404a21001424ff019ca8340018341c0be720f00ce541700ff2814058550000628228800884dc0025a8a203245020004427e804efc000028a8c4046d70100096a52800854ef01d90844001fb3dc0a44a2b000f14c40015e9d40567514000a124e8005dd0b001e2a02057ad1600278222800f14bf00104a12058011e000a120e8339d41c0028487200f9313000d7236811b5c03] _ i bound
  decide +kernel

private theorem finite_19_1536 (i : ℕ) (bound : i < 512) : IsRepresentable (564028+361*i) := by
  apply certified_run 564028 361 512 28 [
    0xec842200f140304efcb900704df0051d1507824c4013040d01c349c09734d114dd4431489505018444400c44220003d1700f14fe012d44c0786c46006d51001454160ec840f01844d104f0443013042d00ee50716fbc1600b24782c70c0a00ac50c007051111a74080acbc01012d43c018441a0ec845b018444501844170003d1500ee4900060d110051d100f8ac2d01304fb102fc19000a514014250136bb41005ed40a00ee47700c74220b7fc5404674b207f946400ee47201844830547425012d49c46d540200af50314894d5000251300ee4790ce844b01424860130404,
    0x1ae42901c34eb09ad411014245c0f5dc2e01304600051d1201304af00884f928b440b1c7b43d1a37c6800c75190639c07014248d004351c240749a0ba0c94012d44d00c74940fc745a0cbb42300f142e004951400ee492007ed04064bc4a0024d1b008850911b5c270ec84350ec849408afc0601ae408014243d014548401304aa1020c1c0786c110e04c8001454520fc7463167e40507f947f1020c15115ec3713efc3101304240f5dc4d01ae4a000495050c9144405ed4261638c5700b24c50873d03116842a012d4f811b5c0a003151411a742901454bb04b3c2101c34bc,
    0x9c7451014542300f146d00f14ff0639c050b7fcf7008851d003151f065ac0600f14db01c34ce1728c8823cb4393aae40b1971c0100734fc01ae48900f14730c914360a38c28099d46a0ce8403014540e0abb47b008251a004ed1f0639c3a01c34cc014250a01c3470018445d01844a4014246111e2c84216745600ac50f0ba0c35064bc0700ac51500825141638c1d01844e8012d475000a51f0ba0c6e0ec844828b44261c3c43407914051638c1400f144609ad4200dc8c050782424003151d00b250405ed44e0abb43700734fe08afc2b00ee4ea1fae43b04efc82014249c,
    0x1c346a0051d1f00f140e0145404080941d0dd7c170786c0200c740f0786c2d11ec47004db4c600af51f0882c2e080941400b24ad00af50c0030d260cfd40b0818411012d4cc006d52201ae4401153406018447701424a91737c240786c3900ee4c403e4c050639c2c12f3c1201454e409fcc060ba0c0f23d3ca900f145c1020c8e05ed41f00c743507b3c631c71cad0024d2401844be00c440f0130462159d44300b24d50024d231737c0d0786c0400ee4ad000452401ae4f90d274231f454250882c0309ad45500c445b01ae415012d4a400884f10ba0ca7005dd2201c3467,
    0x115ec1603e4c24012d4961168414004952100c4448012d465008252400b24a21c694080145446008551418c0c1e1638cc7012d45d266b42f919d45e07d240000c7435353241f1af7c1e008252b0060d220ec840f03e4c0d0130458014542d0ec84a7064bc0e01424030a56c5204f0407018451a01424680021d2a289f42701454da12c6cd703e4c31013045f041dc0d339d43300c446e00ee4f40051d2500f1423013051517a740f0bbbc4d115342b05fc43201424ec013049a03e4c2c000252907f94ac00c44ba0085513191ac590088517018444a005dd2700af51d05ed418,
    0xdc8c5d0ba0c0f00ee4d618c0c5801c34a100c445b0060d31007051c007052a0c91430008252e01454df01c34b100f14501c274850ec840f00735011c2a44000b24bd0145507078240600ee4f00ba0c8100b2524007052904db4fb018446d01305140b7fc0e012d44301c34de0639c5007d243104f0433003152e012d4c40142469004652b0b7fc0100c752c28c940200f1488250ec5923cb417014546a0786c470abb42a01c34f700c74810abcc14014242e00c452c012d44a03ffc0701844c60ec84a70000d2e08384000085525115ec1b0b07c1e008dd2c17a449d00c152c,
    0x666c3d0c914780060d2a00b25270f5dc15014245031ab42e0f8846c012d5010b7fc040043535141cc0b0184461014547b007ed32080944b212842a00af4f8000453623cb4240085522014248b0af8c420060d33002f53519fbc5f01ae525099e45301844ea00705280dc8c5200c740f00c151900ac53044c2406119ac4b012d5210639c6c0acbc02041dc43251dc460012d3423cb40d0ec840f008253115734d0014243603ffc2301304c100855230639cb9007ed2b01454c91c2742323f2455007352f00f152209884a3078246101ae444359840a0666c0c03ffc410ec8494,
    0x1c348901454730dd7c2a0882c0b0073539006d53b04efc114a5c40400f15290ba0c0f012d4d6014243f012d41101305030142496008551c0639c0d00ee4c0046745200855271c2743900885280cfd49d0abcc00113e44a00f14d00051d3900b2534013052a09fcc370ba0c2207f941c014548a064bc2400f14b500ee51724074620dd7c0749f0406149e4d717a7422541c403013045601304c70ba0c6e007052b014543d014248400f1462006d53300315350873cc801424ca00f152035984050de6ca004efc060acbc2f0f7343d17a740f0f6cc05008253001ae47e01844d4] _ i bound
  decide +kernel

private theorem finite_19_2048 (i : ℕ) (bound : i < 512) : IsRepresentable (748860+361*i) := by
  apply certified_run 748860 361 512 28 [
    0x435410ce540813fec0a17a740f0aac4bd01304d312f3c0200f14bc07c2c7d008dd3f334c49e00c153f05fc416002e540008852d1a0ac8001304b90b7fcdf0f7341e01c34ec0ba0c350070538004953d006d53c20e940900ee4f801304a6014242401c34d10f734134a5c42d041dc500acbc3d1153400012d4860e07c08004ed3e0b7fcbc0abcc31290840c0882c260ec845b0f88406007ed3b0a38c450b7fc3c0ec843501424c40ec84810130453014240d0de6c1800af50a00ee518004653504efc20081841500b24f000f14ce014244f180d409012d420541c42e018443f,
    0x2e36452007353b013049e012d44f0ba0c35014246b005dd420060d400ca644a01304eb141cc090abcc080003d4501ae46000ee516008552400f14f901ae43b0882c9a0c9145701454c2113e44301304450de547b116840a00af538078240101ae50f17a748101424f8013046d20d440c0675c1d1677c9f007351d012d51f01ae4ca13fec2700ee4fe0006d43164ac4d007352b00c44cd080e43f04f040200705331299c010dadcf003e4c1d44c240307e743e01304f71299c55244946823d3c1216a4c200ca641a01c3503008850e0ca641708afc5e1f4540000f148600c453f,
    0x1c2744a0ba0c0f0033d4903ffc0b0639c8e09c74030e04c023ac347c204fc76080e43801ae4251b06c1bbcd3c2603375480ade44e19fbc60007354201304f001ae50d004ed482167421004654001424d600af52f013044a2b35c6f7b774811c3c477007ed3e17a7448018444d01c344f07b3c6d00ee5431ca849d01ae40c0051d45216741001ae4a50882c20191ac8d241f4000786c0928b441c012d4b1018446b004654518c0cb301424da01ae4d028b441501ae4bc17a74220782444007ed42008553c0dadc461980c44007351e00f143c3fc74111c274130ba0c22014248f,
    0x675c060012d4f01424fd00f143f00f144a008853007f94ae148948f012d4ca080944c008254607d24040073529007ed47148943d1c5140c0f5dc1d014242b00f141e0de54030ec8422012d5082b44c210e13c40014545a00f146b09c742e2d6143f1020c3e00f14131f4544501ae48c01ae41901ae4180ce54950b8ec28012d4f9004ed4c0891c310ec840f03ffc260f5dc4f033753e000754c012d479065ac370ba0c2217a749400af51a0c91423013043d007054400ee4da0145458014240605475040082542400646313efc7a0003d4b01844f91659cc70b7fc910085547,
    0xdadc1d0fc7430014244d164ac0b12d5c050184513008dd52012d48400c155200f142b00ac54d0abcc0b080e41901ae4030aac419012d4c70ec848107f94200184485014552f00ee53a012d4d0080947a01c345c014240a01454d8007353d0142524115345100ee540004654e16fbc0307f9411012d48807d242d1c2748c36bb4490145478064bc010795c00000015109fccdf0786c2a113e454012d4aa00ee53000f1406018451c0060d4600ee53b0ce841d00f147f00ee529148940b1c5142500885141f45441014253301454360ce8414018454201ae4f00c914560639c10,
    0x988471012d4e8012d4f604c2c08164ac0e00f141b012d4b61c81434007054a3cf746800f14162df7457251dc15161541001ae53e0e04c201c2a452426446017a746e00045570130472013043b1ccbc420ca643c00f14710ce5443004655600f150704c2c5e00315530e04c1101c350f2e364c900ee51301ae42e118bc080e20552008554b014548d0b07c2300b250900f149000af54600af5270051d4e01c349b289f4fd005dd5301c34e900b251b245b4060bcac6801424f10dd7c3c014547d064bc30012d51a1a55c6f1299cb9014242700c4552013051800f150e008854c,
    0x12164092da0468005dd5a06edc4801424e90ba0ca7266b415115ec0017a7422240a47b01424b60891c2800af54a01c34cb00f15360ec840f0aac505330d47301ae4de00ee53400855510085550099e45a098847c1665c36000755b014251e17a740f013040220e94d03aed466014247401305120af8c3f04c2c29014550c00825590acbcd723cb45e00c740f1c3c402012d4d3004954d0f5dc68330d44917a74480046555008555401c34690082558083843d0ec840f041dc0e014250301424c6004954f01304190130418c77642209dc44f013048a5bbd43817a440d099d49c,
    0xc742201c3490013042616fbc2b7e12c8d078241f11e2c0100ee5440dbcc5d012d4bb115ec791a28c28014555115eb400013040e00b24f700c74810070558078241200c740f004ed5e01c354801304a50b9dc500060d560142523008852e178f40421284c9013040b00f145e0af8c60007ed5d121642807824520abb400251dc1e014249017a7435098847f008854a0ba0c0f01c34b501c3487102fc6529084280786c32013042f0bbbc16102fc5400af55500f14c70786c5e0060d57014248e115346f0b7fc5601c34430cbb42d1c3c42f003155a013052001424fe266b41c] _ i bound
  decide +kernel

private theorem finite_19_2560 (i : ℕ) (bound : i < 512) : IsRepresentable (933692+361*i) := by
  apply certified_run 933692 361 512 33 [
    0x4cf2528058e313c0025a9aa00ba0c4800703e3f002771240001dca1a028f3434002706168004c156c03ed78920384a454005bfe028003c534c0291280c00051d630009823c8083510cc03f138940012d53c003c12230002155600030888c0018443c00077285002e8303c02e6f872005fc41300af5a188003c54ec0028aa7a00f7344f00cc063300050956c0360d87400020563003cae2280001158c00c9780400b07c530163861680061142c01d908dc018cfc1b0031ce0a8002c93e000ff28bc00cfa45400c67e0b0004b552c00164a4c031ea417005d061a8004b53000652f884009fcc500159ae0e8004c108c00110a6c00838487006ebe028005092e0027df824001424d4,
    0x505e0e8070a914c01b918f2001c354400448e328013bf13002ef486c011a741400a44a008002155a00028aa8c0113e44c000562ac8021cf47000092acc00ba0ce000096a748004c140000f0d852000ee54f00bd3a11002b7918000ff289a00c5041b000e1a7c8019e301001d9099a00003d68000c2261003e2b01c001e2aac00dadc0300fad26c80ce2d1800179583402e4b404005d061a802f2b05c019ca8aa017a740f011f92190052250ac0038689c000af564000982650003b942000fa484c005ed498003c361e8004c150c00cf18b20007055c00046eb2803d7713000182aca009fcc13000982350058fd00c00164abc00abb433003fca048028e31b001558872001304b4,
    0x1b7d20c80267901c000fdad200145407003e92048058fd08000f0d94400142514000e1a2c80cf71160018a08c2001ae45f000c22248003b95a000284a1a0115341c003c36268005094a00030885c000f146c00b1fa0880020958c002608ea009c7444009ff6068052250c00101c84c01665c8b00c6062a8032ed020000c1ac201615454000c2255002e8303c04d5488a00024d6b0076421100262118001d9086a00648c10008e8a1ce125af2700227c84a0116dc9b0128762f00051522c00535a8401f5a4470033c61680595112c0133a80a023f2437006d6e170006112cc0293c8bc00aac40800018ab50004c134001f158540007354f00021ab480061100c0010aaaa018c0c00,
    0x5bfe568001fb5900028a8ea00d274a4000a2a30803141010058ff88401cadc2300e1e20480051526000f67872001845170106a2088001fb59c00c978c400f7345c003cae46803b211200028a87c001c346400277e0f008fc9020013b88bc001c355f00096a6d00375f0d00008cadc0013048f00e56e070001c15ac0030880a004efc13000a2a150000295c00015eacc00809420000562b0801f490a003e8a80c0018448c00096aa100022154c01453832000af56c007c4210802eef2300131087a00abb40b0159ae1b00541d34001012822011a6c3801986a0c8006b924c0030892a001844c700096a64802e8303c035ef892000af55c0065da14803e210400384e8fc02b35c40,
    0x1d61a2100262126c00f0d8b2001454b4000772b500192301c0026098c00b7fc830145a224805a1b0bc0028aa2c01489437000d728880349108c0483e91c04c7b424005d06668006112ec0513e85a005fc400000e1a1d003ec912c010128120012d4df000d72a500b1b113000386aba011a6c18008d3a010034910ac034ab802007c2c000020ee3b00061136001a4881c007914e300e1e22d0000095d000164a9c0007ed60019536030070f10a00227c83c00ca6444008d364700b8d90cc0015eabc001454af006f36330006110ec0227c81a0250ec2800096a688044f904c02d0d8040018442c000382b9002e834fc04caca4a001ae53c007e3a28808351080001e291c0012d4e4,
    0xd726080051500c02f4e86a02f4447c0026163a80262108c0005eaf401c5142700018abc8003115e001bb581401ad9c08007642110002215ac038e38020116dc500045f6168002bd5c0003869ca0008dd78000052bc8006b928c035b388400acbc20000a12710004b53c00131081c000f14af00039ab10004b54a0014718820006d57700039ab500454d1c000fa480c001ae47400e28a05003b2112001597822005fc40800583e1b0002bd5600010aacc00b424500055e64a8072a10a001bcd842011a742f00024ab9000515240000e0ada0164ac68009f7e2700022150c03eb485c017a740f0065da010022fb010035ef91400ba0c5b000a2a548002bd54c0035c87c00de6c10,
    0xa2a49007daf0100133a85a0080946000b4360f00d6b518c0117da0200088557028b5204802e8303c02ef497c0014255c01ed56128019d707004cac83c001304d4008d3a410003b94e000158aec00988437000562bd0004b550c0028a85c0013046c00c06a3100995904c014ad89200b37c4800063a110000cf5f00008caec01c71c30007aee33002675020010708bc001844840056f2550006b91cc0171da82001425040007729080739d0c000284a7a0099d404005d063700376b09c0025aaea000b255c00514e96802e8303c023d883c008afc380033c61f002025590000c1ae400ba0ce0003c8a070005155c0009858140099e473011f920d00031d5e0010708ba000f154f,
    0x772bd00130b05000164aea017a740f00565e0700271d0400025aaac018c0cd3000232c080070d3c000fce84c00786c1b00bd3a5d00051520c01741902004c2c00003c360b005e9d16c02d0d9720241f42c00078a8900dbe90000038687c03daac2300fb5e1680277114001453854000c740f007d9220803e2122c0035cadc0008257c00e4f6030004b55a001d9086a00782403003f3a150001c15cc001e293a001424cc006e465b0004c11000010aafa0007057c000442b480c08705c05ac2a5c00dadc6000979e230071c7150000e0aea0098848400059291001f0b35c042ce83c0000457f00057aa88003b948c0483e80a001424f4005d061a8002bd56c02c958a2017a740f] _ i bound
  decide +kernel

private theorem finite_19_3072 (i : ℕ) (bound : i < 512) : IsRepresentable (1118524+361*i) := by
  apply certified_run 1118524 361 512 29 [
    0x982008709d00c09c18944c904040f01e0a8bdb902c00fdb042716424175a225003c540c00e6adc01304a4089f24d0a2d118c026090c0ddac2016bb215005095000260a8a00ee55c07642a90907104c00fdb020cfa45c0764211033a106c234d8520aac45007e3a048912514c035ca5a00b25770e1fa5c803b95ec3e8a91a007357f07d9200801cd600173b80401ae4340a83a58803b94a001dca8a0ec840f0e40642805092ec0049b040acbc230bd3a11002155ac40f9872014250f00c2228870fd0ec0f678e20021d8300232c102eef0d02c0086c014551c02fe24b032990cc010aada1c51467,
    0x4c420d001cd5ec2ccb932098841700052c50061130098f680a0ba0ce000e1ab887d15140035c88c013052f0a44a25071a50ac14718a407824ab07cce53004c10c0025aa4a007358405bfe0f02ab13fc005eb1218fcc800078a9d01923010010ab0c115ecb805d061a8070d18009df9e401844df08b4209037230bc22bd87209fcc0b00442b50ce7522c0f2b8c401c35670a6ea3c8a2d1000010aaec00b253c07c560f005154402bd68bc177a49c2c9923103dcd10c035ca3a098841400d726c806b936c1d9086a00045872ddea34802c950c1d90a0c01844e700982988780f07017418441ca8417,
    0x1b5da3483d7729010308640b7fc7800772c1003c552c17418441665c230764211013830fc299080a013041c00c22048031d62c194c96a006d58c0024ac108fc93a0026082a0dc8c9800772c083ec92400284a2c00f152708af61e801256200110aea01c34ff1d5720105e9d16c026089c4c7b42c0024ac08050942c1d908dc008dd8b00562c4804c120c194c93a170ac001d61a55027f31500ceb8720ba0c4803f3a00857ad4e002609ea0130554032461686303090117d99431ab40c0e56e770031d16c11058840675c530018ac502e83250135a802007058700e1a88873a91ac135a9720142574,
    0x2fe232801fb5fc0040b24018447f07642408070d14ccd2891c00f151400382c102e8303c480e88a1638cf80063a11006113c05ac280a20d446400772c4803c550c0040b2231d546f2543220834910a038e38c2241f44700382c083b21120028a9cc274040408b6e328e2250202e5180201ae4240e1524498d790400110adc00b254c05d061a85e9d12000e6ada078249b00d7234805151ac03088bc012d5140810602806110a0025aa7c13efc2000e1a95037a7050117d8340cfa46406922048000963c035c81a33224270098291094ef2104a1d85215eb4170bd3a110206105027df82205fc418,
    0x24ac884b570bc232488a0f8ac3b009824885e9d3cc133a81c065ac330063a40837a715038fc81a01c34b40c6063f017f11bc035ca1c01c34a4144fa950199b27c101c83a098844f05d061a81f9d080171d802012d57704e3a38801cd64016ffaf4014551f0096ab907daf1b0025ab1c00af56f00a2aa502be31d0028a9dc163f42403f3a0885e9d16c1b5ba442d6142c08a9a1d017f10dc0092b0a36bb4640bd3a408466b19c03869fa1728c300078aa48002964c4e8085a1cba4170096aad03b211202f1e83a0073587089f234805095cc2c7e81a012d54400d720d013bf1f0026095c01ae417,
    0x194be0b026b509c15bc93a0ec840f0702602800cf65c00c1b224a054140018acc8271d0001d908dc28b449704e3a3916ef51a0038688c00735770028ecb02e8303c384ea1c0024d98076421102b790000284ada2d7641f0057ac483ec91ac03868aa24464fc00a2a50806b92e0135a81400ee564144fa3c8061118000e0b1c008856c00a2a3903e2b2f0083baa20ec840f00c226d05e9d16c008cb2a01c3507032462f0813f170194c8ca2f2f4340096ab1002c95cc03089ac1c7e4241810e528a3b30b00fce89c0aac41b00772b4826750cc16ff83401424df055620b006b9260227c96a149e454,
    0x404a328051524c01dcaec007ed98076425d03b2138039d487a240a4cc009829d0051564c755c80c1cadc4b0096a890070d12c1d9086a01ae55705c7616803b9560160f8d4078242003c3617001c16400092b2a01844bf00a2a78802096602f4e8dc1ad9c280096ac4884a102c028a84a1c3c43c03c1222802bd64c01dcaac0ba0c5b00a2a65002c9660028aa1a240756f0514e1e8329908c25338b20003d9b0021acd0070d4c009df842012d4ef076421105e9d1200164b1c0ce843784222337c9dd0fc1453804014540c12232250070d4cc35b381200af5971986a35084f524c197680a0786c03,
    0xa2a0d0ce75100026080c0145417076421102be309c1741844014250c144fa21004c14400308a2a00af58f0e3da208709d0ac018eb3c06edce00324623004c10cc2f9c81c00205a005d0637000116806c2c81a105cc0300a1285005154c00188b3c0acbc080bd2200803b966c0092b3a46d546400a12bd05e3d26000e0b2c018449f00562c88eab90ac0182b3c250ec1007642110408315001e280a163f41f00a1299002c95c020b99042022c530cfde330051534000fdb3400c74a700a129c845a100cd0e88ca0666c100b1fa090375f23c0308a5a0ec840f1aeba194bf452bc28578a20046597] _ i bound
  decide +kernel

private theorem finite_19_3584 (i : ℕ) (bound : i < 512) : IsRepresentable (1303356+361*i) := by
  apply certified_run 1303356 361 512 28 [
    0x15eb5110130498014257e07b3c0b080944600f151b098844e0a38c93079144e0021da4008858e018444f20d44095bbd483004eda2014258f3aed47111a6c3414dd40624dec0800ee5990ec8448384a4b611e2c7000f15110184480240740d2656457240a41a013042b012d5350030da31c5141901304c00ec84351f98c5801844a20dd7c5c28c947609ad528012d5490f8ac1f064bc7a018457f105cc2e17a4430018453d163f41c1c904990ba0c0f3aae46d0a56ccb0184492080e4430f8ac12098851cc7764350b07c540acbc2900b256c013045117ce423115349d0051da0,
    0x882cfd3b34c34014541d1fd841c014550201ae46b0795c11012d58c00af59a00075a81fd84150145414516a4191c814030fb240e3b0241c007eda60ec84e004efca907b3c8b00ee4e90ec845b3b0241501ae447012d521018441b007358501845840ba0c6e0666cbc01844161ca8484014553a01844a300f153e2d6148f004eda515eb4031c3c405013044c00885a11fae40b002e5a516fbc4b014556a20d4428013047e008857c00735990ec844800af59d01ae4670f8ac7501844531c3f46d4c9046c0dc8ce60786d5f0678c190678c180ba0c3500885981677c010ec8494,
    0x14552200825ab160041e00045ac080942601ae4c309ad4090f7343707c2c6d0ba0c9400b25a51f4542700315a901454100060da24054414334c401007ed9f0142585014559c00825aa04e0c2c17a74cd23cb42701455820aac45701c34bd01ae50711ec40a18fccbc012d53d080940b041dc06250ec04008857e006d5a417a7519113e470014551d2407444014558101844db0de6c7a16544340675c1e0ec84e0008559600465a4289f432170ac1f28f3436541c44740064010988418041dc3200b255401c359211d142011b8c09065ac0820e9402014554801ae4661c3c42c,
    0x1ae4120ba0c0f09c7455014252f01304da00ac5a83532445012d594014540a23cb4930ec8435014550f0786c0e00ee5701638c610891cc00aac4be01425a801304f6083842c013054200f153808afc0217a749400ee5920f88483002e5ae01c343f008859a11a6c070ce84060ec84a70184539012d56b01c34e60d2741f253bc05012d5580675c01014555f12f3c06014259000465ad00ee57f0ec84220882d8c0dd7c410882c13014258905fc4270abb41101425a426aa45900b25630ce84661c3c47401ae4e24c90418008559d1c6940701454210ba0d2c013052d007358c,
    0xc75b100735980666d490ba0c480ec848112d5c370ba0c8101c35a401455910051daf00ee5861fae47400c45b100315b00030db200f150c1fd84a20ba0c9400ee58d0cfd4240acbc0501454a0018450e01454a400001b20ec844801304c500ee58401304991b9cc1700465ae005ddb0115ec5d00b25902022c2900b256401845690060dac1f5a43e0ec849400f158908afc2f0cfd40d0145427012d591083841008afc1201304ec3598542012d59b008858501ae41f0ba0c3535ec42000f14fd0786c230891c4d01305a82db54150aac55016fbc55013050b17a74350088587,
    0xce5441160042b400641e07914031489419148941801454c51677c933d0c49901305281ad9c0a00af5a71c3c411018457b1a55c3200af5943b43c5d159d4030882c290dd7c280af8c1e0ca6408007359600f152f35324110ec845b141cc6901ae4d70ca646a00af5b301ae4dd013056f1af7c2d0051db400f15660dd7d08014550a00735a816004060060db30060dad00f15b00f5dc89007359c00735a10acbc2c18c0c1211b8d3308384110012db4018455601ae57c00885991f98c272695405007eda309dc42a09dc40805fc40217a740f250ec450dc8c3713fec21012d564,
    0xf154a339d4e3013040d013054400855b236bb54800205ba0ec84a70882c46018455001c34dd0ba0c4800315b9115342301c34be0b7fcc001ae53a07e741001304d52ef04a40ec8422014550807c2c0101844070f8ac061980c140af8c190af8c1807e7432428e41300b25955bbd45c1c3f4f10aac57c115340e08094030786c2536bb40b01c35750675c0001425610666c640a0bc1a0003db80dbcc450a0bc1700ee5a600ac5b724dec664a2f43b11a6c490ddac6b0f7341a004edb701425260f7341723e045236bb43301454b600075b700f15290786c0c00af5a505fc42b,
    0x9884d9013044b1c2a405014544c2e0c4123297c07014259617a740f00f1582119ac3f687446604efc3b0184599164ac2c11d3c0200885b744c244201ae4fb014255d0b8eca809fcc751c71c4701c34f6080950800f158101ae4900f5dc1a1299c9b0acbc45014257015eb4850ec840f07e7441012d57b005ddb9004edbb00f15a200855b33db9c3100495b40666c3607c2c24241f44601304240dc8d2e359844301c341e09c745c242dc1d080941c0033dba0f8ac2b018442a116dc270675c310a38c70080941501c341300ac5b60adac6801305211a28c47012d55e0ba0ce0] _ i bound
  decide +kernel

private theorem finite_19_4096 (i : ℕ) (bound : i < 512) : IsRepresentable (1488188+361*i) := by
  apply certified_run 1488188 361 512 28 [
    0x99e47e0ec845b00b2586104dc6b2b44c3e0648c271638c321c7e44f04efc363cf742016fbc6a014546f01454f201454881a55c02012d5373aed40a18c0c0401844b601455540051dbe00855b80ba0c810006dc03cf74112727c3400495b61c2a42c18fccd51c3c41b00f156d0a29c00241c42a00ac5b80648c0a0ba0c5b01425a935984b800855b6013048c018443a01ae4c00ec84351ca841c01ae5891c2a40b00855ae00855bc01ae4b908afd0f1ca8415014257c17a7422240fc172086435018456f014254a099e4cc0ec84cd0fb240c01455b200b259301454d51020c53,
    0x60dbd1b06c2f0b8ec3a00705bfee6d4dd0648c1c007edc13d3642c289f4820dd7d14018451616fbcb80648c150648c2c07b3ca117a752c0882c1d00ee5c011d3c694b1348c178f40a0cfd418005ddc10ca640700705b90ba0c0f01304b501425a723f2471014254b3648c82080e42f09dc41909dc4180b424120ce846404e0c757a414530dadc021e12cc000ee59a2e0c4b82da0445104dc3b23cb4010acbc3c1b06c021659c5301454f901ae4501f5a44601425bc0648c05115ec5708afc72079147b01ae55a0ec84480d2743e0786c0b1153469018458833dc45e00b25a7,
    0x1c514820ba0c94014243e014258701c342136fa45301ae4b501c358c00825c1265647309c741e00b2597104dcee01c34a801c345601c34dc1c2a412012d588251dc1a2f6e40c018457901c341001454960060dc308094f500885b03b34c3a426440700af5b908094af0aac4591c2742400735c100315c301454ae013045f0ba0c3517a744842a34652ef04370666c663db9c3f0de544101ae4ff113e41a00af5a80b8ec1200c45c401455420795c5f0ec846e012d557004edc501455401c2740d178f42700f140200af5ab1686c6a00c15c4353245223cb43001305253030c33,
    0x1c349201c354b07914b2041dc0b113e45200b25b30ec846e00f156c0f6ccc601844f80051dca115340c01ae4590ec845b11ec40611b5c205bff40a0b8ec6f0ec84350b9dc2b2727c7e014542314dd43d01305141ccbc360e13c1f0184436007edc820864221f4540301c34650bbbc1019fbca601c34980ec84cd01c345400b259a01305300e13c12006d5c728c94523b34c7f014540e00735b41153472177a4fb04efcf104e0c0011b8c2d0dd7c4f00705c50ba0c482713401006d5c8013056d0e07c5301ae50200b25bb00af5bd0d2446c11d3c0e00b257b11a6c4200465c7,
    0x12d5a10ce840b014546d0b07c1b33f14320ba0ca701454de00855c7013050911a6c3f0a38c2a1c274671f9944211b5c5c11534fd167e42417a440207c2cb40ce544e07c2c7b01c34911b06c5701c358e01844f7289f409593242012c6c1a115343c1020c0e01304a0018454d669448f0786c2d0ec844800f152e1f5a4074a4445101ae420167e40d240a43f59324111f6f413339d50e01304bc007edc500af5b00ec843500ee59f385f48a3021c3f115342501454e401ae41128b45031020c1201c357f0f7346a01844a800885a60ce846716544090ca640b00f1416165443c,
    0x35984e20e04c240acbc4a46d544f0ce842a099e41f07b3c410060dd01299c5d01ae48b01c345d11534d7204fc0e1c3c4030130555545b41f20d4451018455b014549d0aac4200acbc65018442b012d5ad1bbac500e04c0d1638c6f0dc8c891c274070145439014255b014544617a740f1ad9c261e12c0400315ce17a442f1f4546a01305501b9cc0201c358401424510ba0c0f0795c590ddac5801ae4a100ee5c3265650e2df7477160043a00735c800705cd0adac8b00f15a1180d43835d74160dc8cf036d041a014257b01844061ad9c0b01455990786c3700ac5cd00f153c,
    0xec85190145590014254d3d36447018458a0130553142bc1117a74940000dd5240740b01c34ee01844cf1c8147a0ba0ca7119245d013059417a74220130493208643500af5b40ca654a204fc7c15734be00ee5bf4c904a101305930ce547511a745c00825d21f5a433007edd101c34070ec848101455a01c3c42e17a740f28bfc451c694d000465ce014550735ad40a00af5cb17a743501ae5270675c4e01844cb00b25bd01845bc2d614110acbcc42d614a516fbd2b20864220de6c27013057619fbc001c2742a24dec1428ecc8901305171659c1e0ec845b424f44e1a55c43,
    0x41ddb62b71c3f01304e500c45d701454d101304eb01844960d244ef0e13c46018450811a6c5908384341b9cc1e00825d33cf745500c15d70648c1d008ddc431ea4451c3f45f0791426240747b0678c610b4240808afc360648c1401c353607e7457359841a0786cd701454f63598417208642200ee5c80145465014256c0ba0c3501844b01020c0100735d400af5b209ad45707c2c890ec84a701844a917ce41b09c741d00f15b41647c2d00ac5d300315d501304cc08afcf51e03c67170acb107b3c130a29c2617a7448014556d1c2741f01c342a2e3645300b25ae0af8c03] _ i bound
  decide +kernel

private theorem finite_19_4608 (i : ℕ) (bound : i < 512) : IsRepresentable (1673020+361*i) := by
  apply certified_run 1673020 361 512 32 [
    0x177a401044c241b00ba0cba00cfa434035ec409001ae468044c2416011d142703daac9602af6c1f001304de00051dd8012a8c150018458300ba0c2200bcac1300ec84810018440801020c19001c35bf0018459a0018451b00ca640601f454bc001454fa00882c3f000f155e016154ac02086481000705d0011e2c52001ae55f0240741a001305c0036d045d02407417000ee5c90163f400000025da0304ecb3001ae5b90014258800786c1a036fa46f00051dd50014259301299c110241c41400ec842201f4546000021dd90212840400ade42102b35c3700b4242900145577000f15ca015eb458001425860014557f00ba0c35001ae53b0208643500a0bc50,
    0x14544a000b25d8011924c6000045df01f9941900dd7c0c0099d47d028c9404000705da00d274800115ec2a04a9b40c00cfa4020208645b0102fc5102e3642f00678cf60167e403000735d60119ac08001c3541000f155b001c345e00ec840f000705d90240fc8402b35c6a00838444001ae47900ec844800dc8c9200ce844c00030ddd0180d4230013055d000f15770014241a035ec428009dc5950018459401971c760018453b001844560014558400ba0c350005dddc001ae4e5017a740f001844290007edd4004efc5a0002e5dc00a56c1e04c904630180d40e044d741c001c3472007e74500164ac59015074e400184471017a745b00184445001305af,
    0x9ad43e0353240b01665c1901665c1804015402001ae56302022d310160042c001845d2001ae4ab009dc40e009c741c0293241200675c4700184476001304cf03648c4600acbc4f00060dd9001454ec01f45452015eb4630384a41d00ade41f004efc5d016a4c2401953c6a0330d49f00051dde000705d8028c942d00024de00177a4190177a41800ec84350177a40400ade412000b25a0023f2425007c2c200013050100ba0c0f001845ce00f8841700dd7c250265643301600405011ec467016a4c0d001304cb001ae57e012c6c280541c4d102e4b4d0007c2c1100ce84740081840e00024ddf017a743500ba0c4800d2753201a28c3c01bc9c01023f240c,
    0x14894fa007b3c04001ae585019fbc1b011d3c4e0099e4ff0013058d000af5d40007eddd0004ede400882c6907f574a400ba0c35000f15c800051de1001ae44c007b3c1d0241f45301299d6a00dc8cdb03297c1e01a55c77028b44c6000825df00ec842201c2a40000666c7a0000a5e400ec848100adac770546d42503297c1301f5a4da000ee5ab000735dd0012d5c70006d5e10081840403532426035984c400ba0ccd001425d0000855de00ec840f001305d9000705db00ba0c2200f5dc80008afcd600ec8448000f159d000b259f00184442009dc423011a6c010546d40c0012d5c100ca64d00177a42d001c354c0405446a004efc0c000885d60293241f,
    0xcfa41101665c3401de5c69000855dc0248848200ec8448017a7435000315e70165446901c7b4b3001ae5de00024de8011924290177a4a300abb4590165454f0336144900cbb43300dd7c2900ec853f009fcc5e000885d3018fcc02001455a4001c34f2001ae5c302b35d2a00ba0c4801737c850304ec37000f15cd00184554001ae44200dd7d64014c84550013055f03739459001c34a000060de1000b25df017a742200ba0c94001454860635e41f0266b45a001c3420008384a6004e0c3304c7b41a00ec845b000ee5ad0014556400ec8422011ec40300b8ec32000315e4000f15da038894cb02f2f46d017a740f001c3411016fbc6701c7b406001ae5ac,
    0x12d57a000f15e800ca64a6001455d4001ae4020012d5c003021c020083842f0018455100acbc54000885cd000465e7001ae592000195eb0099e44a0002f5eb00ce841100882c1f0008ddea01638c68000c15ea017a74480065ac0102f2f4ac000465e90014552800f6cc0a00ec840f03cf74aa01f5a48b00882c120289f444000b25c9000855e000142576000ee5cf0099d42102c70c97001454760014552f004efc1d00bbbc0403cf75050161542f00bbbcb5001c341b0547044d001454c707f5746900051de4001c341604ccf457001c34620099d410000885e600a56c3000f8ad960099e44c017a746e000af5e40018451a000ee5d3012c6c92035d74b4,
    0xec8422011a6c24001305be000705e400ba0c3500b42404000885ed0240fc730104dc56001454d3001425dd001ae5c7001455d20099d40302970c110014256f00b8ec06020d440b000f140d000f158c0012d5e202664c070384a41e001ae42f001425a203021c2f000ee5be0102fc8802f0840903b2c48000648c0100a29c10001c353a0384a41300f5dc8a00b07c3b000855e1011b5c0c02e3640e0163f404000825e900dadc2401677caa0177a43f02031c4e0119ac0c000af5e60013051c017a742201686c8f0240744d000b25b704501409000f15b800ade42501c71c43017a751900ba0c0f0014548de16a5c2b000c75ea00003dec03aae40500f73404,
    0x157347a00051def01c3c445011ec42f01bbac2e000f15e3017a746e000f156f038c84093e9bec3401c80c1a000315ef001ae42901c80c1700024df1008afd430289f401007914470191ac3a001ae56c00145562015b243b049f046d00678c53001c341a0002e5f003571415001c341700ec8422023d3c070007ede10164ac0000f734f900ba0c94001ae5750018445701638c050115ec2c001c343600dd7c2000ce84010065ac5f0178f495000025f005bbd42a001ae40800aac4aa01bbac03011ec40200ade48802664c2a012d5c4b00051dee00ec84480018455e000495e7001844ea02b71c4f016fbc490000a5ef0098850a02f0842801cc041e02970c20] _ i bound
  decide +kernel

private theorem finite_19_5120 (i : ℕ) (bound : i < 512) : IsRepresentable (1857852+361*i) := by
  apply certified_run 1857852 361 512 30 [
    0x6b93e41953c8f040830e8244954701ecf4141971cc705ca304800b25af006113c40ec84480457b028018453c001c17c81299c57004b569400ee5ef02be30980e04caf053751980ba0c5b005152680ce8463002b17b800705e703b2120427554080050971820e946c0ed0f09417a745b0381f20800855df004c13e8289f4300b1c31e4159d404003b97680ca6453027f328800495ef0859d5e400b25c0045a11980af8c0b04b575b80ec84480061131417a74940051526428bfc1f026751780aac4400592b138012d5ab0592b00411a6c500c7550e8149e40308f4f0a80ce84c4001cd7681638c2c0b8310343d0c487,
    0x1f9d0c40ba0c94005096980f73587036b70140c504240a42115401ae43f0813f01801305d80835141429084a4006b9004118bc97002c973400f15e7004b562407c2c8402679144014555c032991280033df7004c143820d4567001777d83409418002c97583b2c4070070d408116840b004b57540d2445705f8d18801ae4bb0a4670286a4541407eb902804efc3c03b211b84c7b4dc05e9d2040ba0c940051565800885ec027f3294115ec270a2ff1880145504050731b4013056b0070d2780f5dc580013b7d40142573026b506800825ef006115240adac04056750b400315f405e9d0880cbb44b05cdf248005ddf3,
    0x46492e400f15c0006116b40b9dcf806303114330d40303b210d40ec84940ed0f118065ac04006116b8012d5bf002b17c420d4410070f149801c348c0022174813efc2404a671a4012d5e40b6d50241299c070cec91180f88487006111e823f24280372332400af5dc0bbc102801ae430004c17b800855e70474508409c7498005153f4005ddf8006114e820d4440006113540d2742c04fbf034065ac2f0c1771a80ec8494003c570808afc47001fb7c40a56dc307d6910411d1410001b57d400f157c0206109813efd7702e8308826aa4df08fc902400705eb12c4d4540021df80375f49404e0c3700215798164aca0,
    0x26b50142ef04b0002c971801ae52f048590442752443000117f801ae4ef002377f400735f8001cd7942022c0b02e831b82ef34b300611154041dc63006117c401c3560001cd79800ac5f40107715401c350803f1d014289f49701f9d0481507420001477e800855ef006b96082df742b170f90181f6bc200784b05800ee5cb08f2d09800b25e40457b478543142302e832041c71c53002097e800855f0073a91d401425df006b9604012d5b007daf0442f4447f0e27904800025fc005096340891c1b08f8b0782db542802ab11244b3d45f00515448177a463006110f840304040835108423cb40b027f30c801ae55c,
    0x83510e818c0c640bbc1038018456c050af13800ee5eb026791680675c03006b96a40acbc7f0224726400f15af004c15680060dfc004b56d40a0bc830a3b311801ae5100061109400ee5ec019e30540ec845b022470841f4545c0070d4240024dff05e9d1b8006d5fc02e830d4355c408083a50b817a740f0282f1b4102fc1f003b977411534470070d1a80f8ac8707dbd0380891c10028a71580ba0c0f027f33a8018440c08fc918801ae533001cd7d4013054c0808b098240741b006b93142df74af01e45118240fc1c080c70441686cb003f1d1045c3e42b0220b62400b25c70903f05400b25fb003117f40af8c10,
    0x3ec90c824c7413004b56d80ba0c48004c16040145433000cf80800ee5fc0375f19812a8c240069f7e40abb470002217e80dbcc570d95505409fcc00006b97e40f5dc3f006b963801ae5540a32510817a74e003b2141801c355c05de91280f73428055cd1740648c3b019d70b84a2f43302b2f1040ba0ce004aa303409c74530070d5140ca643c12cf506831ab4400339507801ae534003c572400495fb050af06800825ff18d79144142bc17000878080130577058014040ce5413033a161800f157f02e830d4332241b07203144014259f03dcd0240ba0c940cc89058165448707daf03807e74b8004b571417a74a7,
    0x2bd7a41f5a40807241034000a6070d75d2a82ef0413006115b80ca645c04fbf4b401425e001f9d07407b3ca80070d26401ae4b3001cd7b404efcc30646b1d80a0bc2f0b58501807e7414020391e41c3c43000065818150744c0c6ad0e417e340b001258140ade4270070d2e409dc48b001fb80801845040277112401844c302be306800f1584002bd7c807b3c0c001cd7d80dadc730206105416a4c3f006b93540ba0c5b005097e40ade44b0ca5f04801ae4df001258040ba0c0f0a2d11b7564a43f006b90c80af8c1c0931d0780130507001258087a4141b063031a83657c4b001b580420864e0002c977801ae46c,
    0x3b210881c71c2f02e3b0a42400c780051538401425e80070d03400ee604092210c8006d608032991380e13c0b0375f0b801ae4a8005156980a38c300ecd32740f99c44170a50580ec840f0d5712480f5dc07164c90180ce84140cd310c401845b302f2b42862744071a96902409ad434003b97b408bec60033f506801425db006b9738012d5ac003c58080cfa41805e9d1b801ae50f083510e400af600037950081c9042402f2b0142d6142b071c70080678c331135d0c420864480d6b509808384370020980400b25d30f4d91180dd7c03045b719817a745b0bbc10780882d58002b18080ba0ca70012581801845e7] _ i bound
  decide +kernel

private theorem finite_19_5632 (i : ℕ) (bound : i < 512) : IsRepresentable (2042684+361*i) := by
  apply certified_run 2042684 361 512 28 [
    0x13054901845a8000760d16fbc3b0009e0d1c71c073aae5cd014556c012d5e90ba0c940060e0a0142604594743201425a8161541512a8c430e04c16012d5b311a6d49251dc080ec84ba0030e0c013042501c346c36bb47133f1413244940659714d7014260201455cb01ae4260ec853f0ba0ccd00b25e8104dc6a04c2d6b00ee609014259009c74062c70c0301c34fa007edff01425e535ad40401c344228ecc071c3c43d01c34240082609593242b01ae5ad0795c880dadc1e213d5680648d013648c2000885e901ae40b0adac0a11d14540051e056a5a42807c2c3201ae4bc,
    0x23f25290abb41c01845360051e0b191ac251971c7c018447500af60c0abb4150033e0f4e3142644c252723cb409014552b1c2a42501ae5a40060e0d0b9dc1f01425c512f3c1b11684fa1980c0c008860601c355412f3c1604e0c8f1bc9c7901845470675c3e191ac0c3021c0119fbcf017a742217a74f31c71c2a0de9c0b0cfd4694e3140b007ee011c2a40c401541a008860b008260d01c354f01ae41901ae418216741d2cacc900060e06099e4070051e0917a740f004960918edc1711e2c7201844d71153419115341809fcc49402a41f2c70c2e083843b01ae56607b3ca3,
    0x102fc3d000161317a7435014559f065ac654c7b49b006d60e00885ef0666c1d365541000885f501ae5f415eb46117a744801ae5d6083840400f15b901844b3012d5f6178f424241f4aa014560b44c244e008560f01305c900c76100ce848617a74941665c1e0ce549b01845c6013058c01844b907c2d1f0de9c2901ae59717a742200c461020864351665c13164ac46004ee0f00f15a50ec85d7424f41a01844430a38d12008de102664c0d00c16102727c4a01ae4c4004960a01ae5a028fbca117a740f516a41a1f5a42b241c406516a4171980c25118bc7717a74350f73434,
    0x1c2a44a04efc1f339d475018448c00af5f901c340300ee6060dadc9301c34e1165442000736050a38c2b304bc0e1674c3704efc12065ac131507449004961301305a600826140f5dcae1020c17013054e105cc001654411013060804e0c2a167e48c0ce540a3ac344b0ba0c2218cfc3007b3c4d1ca843818c0c5a07b3c3b013056a2da0440013060d007360f40064490ba0c9421674ce080e5242df7469245b4830ce840d1c71c200a38c060ba0c0f00f15c51020ccb2086422003161336bb4050ba0ce0365542101845eb0aac4a1018446f7f4544104e0c071c71c110ec84a7,
    0x9c7439bd5acac01ae5f617a740f42a5c4500f15a800f15e61299d231af7c3d01305c800af6153ef4c1b170ac1e01425b8012d5c60acbc03018443200ee5f00de9c190de9c18578b40a006d6130082615170ac1314c84091647c1401c342e384a46f2d61432007ee0c01ae4de17a74a7163f4190130598148941d0019617007060a265640b0060e124b1343f89da4aa1647c1f3739445012d5f417a74221c2744b018447d593244c7bbe44240694380ec84cd00f1604212841101845f001455f500ac60f177a4e20ddac1f0184486115ec681953c15359b4c801305ae17a740f,
    0x73602330d59b17a746e13fec2801425f23030c070aac42901305bc1c9041a012d60b2d614ed1c90417008861a0cfd4db17a743520e943419fbcdd13efc14305dc5901ae4e70cfd4022656410007060d216757c018449117a74480ec84350130497065ac5e216743b00af60501c349f3297c460dd7c0413fec0900f15f47a414012db5403332241d0aac408385f45a01c35d008184421737c1b20e94620ba0ca726aa406014560c01455c901ae55309dc41d0786d9b004361940544233322476578b42716544c200ee5db28bfd8a09dc4140ec8422141cc2713efc3208bec10,
    0x1c35d9099e43c11a6cf90ec84a700b25e123f2463006d61e0cfd404008261900ac61b003161d004661c0000e1e01ae47001845b601c35f426d440a1665c2400f15d600ee61401c3469012d5b80f6ccb23648c8000ee5e228cec2423d3d0911a6c3b11ec41911ec4180675c0233dc53c00496190666c5f014552d0ec840f24074aa07b3c2c0dadc710cfd42f1665c0d01c349301ae49e00886172400c8e00ee61817a74cd099e4b801305f10145500241f4153cf741420d446101305b012c6c5231d5407008860a3daac542db542e0b8ed0b01455012b62c8754314ae402a474,
    0x149e45a0049618012d5de3021c6b00af6090675c070ba0c2200f15dc01ae521005de1f17a746e0ca640401844e1164acac1a0aca17f4542701845ca0aac5070b8ec39018459728b448201c34000adac022e0c4340ddac3d0ba0c0f0e04c3a007061f07c2cde014559320e941e115ec6324494c100f15b30ba0cba11ec41c01455a12b35c1c0d274250b8ec600ba0ccd20e941311ec4150f5dc987f4540a1674c270ec843501ae47c35ec42a01c35b817a442501455145bbd47111d3c4c01c35350ca64d701845720ba0c94014550d86f841f01425d101c34b01a37c120d2740c] _ i bound
  decide +kernel

private theorem finite_19_6144 (i : ℕ) (bound : i < 512) : IsRepresentable (2227516+361*i) := by
  apply certified_run 2227516 361 512 28 [
    0xac61a01ae493007061e1c7b40429084c9191accc01845a5008de23004962100c162314895353297c2b13efc8e08384031bbac02099d41c3648c261cc043b305dc1a09dc4570dadcae305dc17018459501305671971dc6253bc040ec846e00856140dadc651c80c3700b261d0bcac002736c8615eb4d00675c2a09c742f01c343101c349001ae57619fbc501a28c6d01455d3007ee193648c0b00af61224494400012e222b62c7001425d20ce84c32031c9a2656467012d6193021c4c28fbc320033e20167e4aa2031c84099d4a50ade48f1ce74a915074030130405177a44f,
    0x1455c11971c047f6c415008860f0033e2504e0c571638c1101845240024e26388940b013057e0ec840f099e48d0acbc3701c344e289f45f530840a01c347b44c24f517a753f005de250b4242400ee61d01844e701ae4410051e2400ac62511a74770ec84221fae4f00085615099d40401845290ba0c0f083842e208640f3daad1511b5c1c065ac4168744770de9c5d09fcc2f01845d62d614370b4240d01c35280bcac310ec840f253bc2d00c762301425b6014553400b261115b24180ba0c2211e2c130082622213d4230cbb40d01845ec00f160900c46230ec859e01c35ac,
    0xaf61928c949b005de290ec840f1fae41101455c3701547e04e0c5301305e10ec8448013060601455e74a4445a1a28cc73739455008861c15eb432142bc04104dc69012d6240838419014261300f16151f9941f01ae54101c360301455ed17a740f0aac43601c34402db5445013054f01ae5c9001962808afc4a1ca843401ae54a007ee1c15b247601c354436944021c7e48801425fe304ec180ba0c351f454631a28c010abb41817a74812ef3480014554e0678c0b49f04aa1c81443099d42d1638c20005de261c3f4780ec843507c2c08148942a0021e278e9945549f0454,
    0x1af7cd6384a4003b34c09142bc8b018445a0051e2c4a444be0ba0ce01e03c7d01844281677c290051e2b09fccae5bd24030ec84350ec849401ae53220e94687f6c40d007361f4b0447a177a42b24dece1014559720d448201ae58001c353d013056f0ba0c352485453119244600ee61c339d45900f160801ae5e60ba0c5b81e241901ae4780bbbc11148947f018440901c34e31638c9a1677c0800886121bbac07208656501ae4740ec84221c9ec7f1cba47d0dbcc9b16fbc45008861b0145575157345700ee62140934a0014553500ee60f1659c152086448007361e1a28c30,
    0x795c2d0dadd440dd7c8a11b5c080ec842259474000de6c41635e41c250ec160a29c6f1fae47649f0427102fc0e24074bb00b262512d5d63384a431099d47833f140500af62c687446911a6c2c3aae40d26aa40c01c35010f8ac7f007ee2a0678ca80dd7c8e1f4541b17e3465018447f401542101c35a31f4541601455a718edc5e0ec845b01c35c53b34c6000ee5f901ae58300b261e012d61409dc4390a56c8700ac62601c346f0c5041e40154100af8c390acbc3b01ae46a17a744824dec415932527240fc1d248549b115348e0c5041311a6c050891c0701c350e330d45c,
    0x1c345117a443b19fbc2a0b07c780af8c9e0dc8d9c01c34154fc042c15eb43a0acbda48e9941d01c35b700ee619004363023d3c3201ae5a71e12c1d0f8acc424074158e9941401426110184538099d42628bfc330ca64691e12c1404e0ca901845d431ab4aa0ec845b16fbc722656444289f419289f41823cb405271646424dec4501426000ec85061615424012d62a00ee60b00f161600856270ba0c6e083855001305d67b77578157346901c36181c9ec0901425d40aac49d17a745b3648d8101455dc01ae482012d6281638c1a8e9943701844391638c1701425f63aae424,
    0x20864221971c2407e74ce01426170666c1e0aac4df012d60500f15d4018459166d3473177a415244945c47144a9008562b01ae59d01ae5e701c34ea141cc5f341b45e013061c1fd847a33ca4431ad9c720030e331971c0d07c2c8f1e03c2909fcc0b007362217a44201c3c4761c274b40d2440201ae60b0a56c59013060c241c43a00ee61317a746e0aac4684a054210aac40c3db9c290af8cab17a4411014260b0024e32005de300ce84820de541c01426060ca659c003163100ee63001ae58d0f99c6301845b201844581659c0a1e03c080060e2e00ee5fb0dadce201c341c,
    0x16fbc4d01844a01fae4152f084770ba0c3535984c000c46362673c4033dc421170ac5f49f04250a29c880aac42d13fec6714c844e00f15c7008de36359840000c16360d2741c012d60a12d5c4c01c360500466341bc9cdd1bc9c040d274150795c4b2d61431014558020864353297c600d24412007ee34004363549f040c00f15f101845600ba0c2224c748f0085632005de341c71c191ce7404018460a00b2633254ac42530840c0678c6d0ec845b01ae4ae0d2442f01305990aac404119ac1201c353c0ec8481018461b0cbb42e355c4571b06c9e1f45503116844e0838474] _ i bound
  decide +kernel

private theorem finite_19_6656 (i : ℕ) (bound : i < 512) : IsRepresentable (2412348+361*i) := by
  apply certified_run 2412348 361 512 30 [
    0x271d0a84e70408001fb8e40184544006b98240dadcec0ce750b4018457f02e3b03400b2613000c38e4005de380a2ff1782568c6c005098140aac40b005155e40142620005155f40ba0c48013830940184520013834c42b44c53026750241659c1f036b71a40ec840f004c16a4167e48b18dcd1f801c362405e9d0880ec844803b211b809c74070a2f31d40145573005097b401c35a7013bf4f41c2a473046d72282ccaca8002c98a401455830384f008339d4040b92d084150746b004b583801ae454189d10084db8c6c06303148012d62702b2f11815eb4300070d0f801ae49708f8b1940666c2c02e8320400af61f,
    0x349d02811a6c540709d21832a6c1b0070d70800856300d8591782932544006b9068003163b0808b02801ae417059510c411e2c3c067ef1080ce541c027f307401c34fb020e11185bbd4240a4c90442b05c07033950540cfa45f004c18a401c35380714509817a749403b212e854974230592b10418edc13002c98e41ad9c1f0cfc52f401425f411c511482727c2700515638018444f04b1b1182022c0416ef503414894840c1772d4208645b06b670480bcacb00474f0f40b8ec24000938e811a747f02ab10981c5140b0061127428f3457ec26d0680046638046e32241c814140070d748165440005e9d0d41c274df,
    0x901d12819fbc44005156180b8ec3803ec906400f162b0379b044384a47f07d152880fc7423057ad11801ae4fc0a33b09417a745b131ed0b40ec84a70051578428bfc2f145a90380cfd4640c087038005de3c03d7718400f15ef093b707401305db026b500800ee63c03b2108814c844b03f1d038598641c000bd8f801845700ed0f2e40d274270835100801ae57b166190542b44ca005e9d08824465231a2cd0f8012d5ff003c57682022c2701ecf084014561f1130906889834a0001838e400886270f6ab0f80d27433070a93980184584027f3034240749802e772a4012d5ef128154e801455f30a2ff00807b3c10,
    0x5ca30181299c7f0874b0e81980c1b001838f8304ec6c00509774170ac50070f10280ec8448040bf06811a7497002bd8c4177a408001c18f82919ca303e670981615413004b583401845640e17d064385f4180376b1081674c10072b71b4041ddaf07d151b41c80c0b033a12a8148941311309354594745c0a4210e80130613082190d401c361706303238305dc97006b92980ec840f045b70341f6f4b80454d0540f99c0b05e9d08801ae5c810d2d1340051e400bc151c8163f4080a2d10342e364570b1c32d40ec845b006118340de6c2001e45354240746012ab5014008562f02c1f114516a423045a10940b9dc03,
    0x515628289f4000da130643684c18006b90e407b3c0703e2147801ae63400515584250ec3f095a332801305940780f09401455500720304800196440199b2580ba0c0f002218d50494c4807d6900817a745b0051579804efc5302e3b3f401845c802eef1641728c2b06b6707807c2c1c05225094005de43071f91040e04cdf07daf1a401ae5af0db410281e03c0c02e830881ad9c13057ad1c817a4423005098d41c3c42705de90a412c6c5c07daf0840ce848c14b791842086448004c15d8339d44c03b2120401305d30732f1c4148940c0010d9080ba0c0f019e312804e0c38077972f800af64005e910381f6bc10,
    0x36b70f4008863b0070d25816fbcf80a5ff0b8081847f03b210d4013059c006112c411ec45002e832e817a752c0813f2b820e9458033a11d401c35070541d06401425f803e67068102fc280a2d114401ae58808fc90f40ce843f0009391817a745b100552940ec84a7006114240891c3c000c59140aac44b071f902486f84cb01ecf0a80088637005098481647cdc001fb90816fbc20006116e817e34180070d73401ae4640acd70f83b024380295b104014263409aa9764208645b0061129401c34a405e9d0880fb24a80061155401425ff1c0a91a40130618059d31e401426370008791400b260b05ca308400b260c,
    0x3119241ad9c140004b9280184514036b70541cba410004c18b8241f417002159042086448002379240051e4800305924018454302e3b0043db9c230379507801c353005f8d0780ba0c5b036f301400af643002c99143fc746418d79324384a42308fc90580de5413004b57c417e3413006b91741de5c5007e651844cba41b020e10f816fbceb0f6e70380033e47132e90581cadc8303dcd0c801ae63804bcf124008563c071a50041953c6c0e129038164ac03099ad0e431d1c8f003c57540791443004b5908005de47071a523426aa414002b190400f1628006117b800ac64707d151c811a6d1c006b9538160040c,
    0x5e9d088177a47802aed0c400736470295b014012d64809029034426440c0592b0180ba0c0f13fa90540ec84a70020992821674000070d2181fd8497003c57a4007064b03d771a8001964c18d79344014559002ab11e8424f47403b2108814dd4900cc350980ba0c48077971387f574c8132e9394018463404a6719800af63b0b7dd0b401ae4ec0808b1380ade4a8003c58b4012d64416ef51c8001964b027f30a80ec840f004c17880dbcc2c0070d894177a5370630323400f164303b211b80abb4000031d92401c36330ad8b10411a6c9006b670742ef34430271d31801456241024d3e80dadc1c02e3b78801305b7] _ i bound
  decide +kernel

private theorem finite_19_7168 (i : ℕ) (bound : i < 486) : IsRepresentable (2597180+361*i) := by
  apply certified_run 2597180 361 486 30 [
    0x58e32b4018463802f2b3a890e8477006118c81c81418059df1842b35c60003c57c81c2a43b105ab26401455770271d0c80acbd27019d708401c3447004b59040aac44700119938018456f02e830d43d7543b005157d817a740f0070d42801305f30727b3280ba0c5b000939380a56c2c001b593801c358702e77174702a450001c19340ec840f0000393809dc428006b911401ae50703f1d0e8254ac340021591400af64401f0b178004964b004c1778240a424034911e80b8ec04002158f4339d45c005158a41f6bc9c02e830881fae4040474f0180184558164c915401c3484032ed00849f0470002b191808afc20,
    0x19d70b42664c2f004c1634265651705de90c800466500d95501816fbc2302ab103800b26430ce750f82cacc0b006b90482970c5c058011d80051e50036f3234389e4580709d138013060f09d9d184898346007d69398116dc630384f19812a8c840051577801c35bc05bef03813efd0c006114741f454170070d868687441805e9d0d40ba0c48083511c801ae55802e832040666c330070d1280033e4f09221078105cc6b003c57e420d4433006112d800b264702b6b25809dc483013831a801306070901d10401c35f0065c710817a74a7046e33743297c64070f10381c2743706b670540ce84830a2f300420d443c,
    0x3c59041299c14099930a40abb4630376b0f80f6cc7704bcf0c800b264f0b7dd1883aae443006b91d40acbc9b04aa303818cfc1711405014118bc8308fc93a8012d61b0b7dd0340ec840f002b194413efc3702e8308801425f71135d2442da041b001c193801c35b40821920400ee64b0b6810580f6cc600375f074004365304fbf0e42664c0804b1b01424464330070d4b814dd434006b95e801c357003e211782ef046c019e309417a745b0ca5f0c8041dd400070d72431ea41805de92540aac4230c755084250ec1c004c17540795c100020994411b8c540acd712401846270943b054251dc37082190d401ae41f,
    0x478b4340f5dc040454d1380ba0c48006113e8115ec37131ed0740b9dc43006118e8119252b018e77e401c360402771068004965308f2d0184c7b41406c1b11826564030070d6f820e94c4003c5948013040b0061151424075740454d0a43d0c413059f931801845c7000cf9545212403040830c8545b4f4072032b41c9ec340384f0640e13c18045b717811b8c170375f2880046654005097e409c740306eeb06807915530874b0781bbac17006b983b11a140f02771164018459300065954341b45f005098680130643004b59140dbcc001e959024115340802ab10082df7424032ed1c412c6c2c15e2d1f817a74a7,
    0x7daf0181cc046b0591f0280ba0c5b0cd310c823d3c2c02b2f0840082657006b90e8178f400087874280bbbc28006115c40ec84e0006b947804efc600b32b03408afcdf02ab12480033e58000059640082658001cd9380acbc1003d770b41686c040070d8d40cfa42401e5705401c35a802e830880acbc530902914801ae5b005e9d1b824c7404151c10840de541f03d770040ce8487068a32f423cb42b02eef02400ee65408f4f0140ec844803b211b8208649407e650840ba0c0f002c98980ec852c040830f800826530070d234164ac13090b71740809597003c58781af7c580784b5b8018452b0271d0b800ee64f,
    0x4b586817e3463002c993836d056f05e9d2040678c67006113f41299c100199b09801c3458006b9258014260f03b2108807b3c370466b5c401ae4f4047b114401c3648004b58d435d749f004c18a80ba0ca702b2f108007ee5305e9d08837394db004b58b41f6bc2b002b194801845b8022bf148007ee5003e67134012d6530cec93d80666c0b001259641647c27004c16d481e24c7053752281c2a4e3022bf12401c3637006113a415074580813f04420d45df004c16e80678c04002219140d27434038131380ce54830739d178208640f09d9d3c800b26530061153401455f402e830d40ba0ca7020610e4141cc43,
    0x22194481e24d303db30a817ce45c003b98a417a744803b210d40de6c40019d701800f164b0018396801ae457099cf0f818fcc2c02eef14423d3c4308219088208644810a3907417a74940c08709401c3408019e30c801455d4001fb95800ee65007eb92b811d3c0805bef1780678dac0070d81801c34ac000cf9741c7b60007241154012d6370916d1c401ae503006117d4451642f001b5964012d61303b210d400c465c004c18883021c0c09003248115ec50072411040e07c8f083a53782d6144700611724008de5c04a6708400c165c006b96240ba0c0f0eab9178014558c0779719424c74880a27d19800f163f,
    0x6117b4191ac3b0dce50a41c80c0c02ab142801c351f006b94a8241c418058e31e8008265f020610f4178f43b002c98f801844e40e1292480ba0c0f0599722818fcd6b1525d0e801305f800215974519441f0466b2b408384800070d2f808becd80070d0a40cfd458003c5894330d447019e31f40ec84480474f0a4000765f146510480009e5f0646b1c8265643f] _ i bound
  decide +kernel

/-- Every integer above 9314 congruent to 146 modulo 361 is represented. -/
theorem class_361 (n : ℕ) (large : 9314<n) (cl : n%361=146) : IsRepresentable n := by
  by_cases tail : 2772480 ≤ n
  · apply square_divisor_tail n 19 4 (by decide) (by decide) (by decide) tail
    change 361 ∣ 120*n+169
    omega
  have low : 9532 ≤ n := by omega
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' low).mp (show 9532 ≡ n [MOD 361] by change 146=n%361; exact cl.symm)
  have eq : n=9532+361*i := by omega
  have last : i < 7654 := by omega
  by_cases h3584 : i < 3584
  · by_cases h1536 : i < 1536
    · by_cases h512 : i < 512
      · have h := finite_19_0 (i-0) (by omega)
        rwa [show 9532+361*(i-0)=n by omega] at h
      · by_cases h1024 : i < 1024
        · have h := finite_19_512 (i-512) (by omega)
          rwa [show 194364+361*(i-512)=n by omega] at h
        · have h := finite_19_1024 (i-1024) (by omega)
          rwa [show 379196+361*(i-1024)=n by omega] at h
    · by_cases h2560 : i < 2560
      · by_cases h2048 : i < 2048
        · have h := finite_19_1536 (i-1536) (by omega)
          rwa [show 564028+361*(i-1536)=n by omega] at h
        · have h := finite_19_2048 (i-2048) (by omega)
          rwa [show 748860+361*(i-2048)=n by omega] at h
      · by_cases h3072 : i < 3072
        · have h := finite_19_2560 (i-2560) (by omega)
          rwa [show 933692+361*(i-2560)=n by omega] at h
        · have h := finite_19_3072 (i-3072) (by omega)
          rwa [show 1118524+361*(i-3072)=n by omega] at h
  · by_cases h5632 : i < 5632
    · by_cases h4608 : i < 4608
      · by_cases h4096 : i < 4096
        · have h := finite_19_3584 (i-3584) (by omega)
          rwa [show 1303356+361*(i-3584)=n by omega] at h
        · have h := finite_19_4096 (i-4096) (by omega)
          rwa [show 1488188+361*(i-4096)=n by omega] at h
      · by_cases h5120 : i < 5120
        · have h := finite_19_4608 (i-4608) (by omega)
          rwa [show 1673020+361*(i-4608)=n by omega] at h
        · have h := finite_19_5120 (i-5120) (by omega)
          rwa [show 1857852+361*(i-5120)=n by omega] at h
    · by_cases h6656 : i < 6656
      · by_cases h6144 : i < 6144
        · have h := finite_19_5632 (i-5632) (by omega)
          rwa [show 2042684+361*(i-5632)=n by omega] at h
        · have h := finite_19_6144 (i-6144) (by omega)
          rwa [show 2227516+361*(i-6144)=n by omega] at h
      · by_cases h7168 : i < 7168
        · have h := finite_19_6656 (i-6656) (by omega)
          rwa [show 2412348+361*(i-6656)=n by omega] at h
        · have h := finite_19_7168 (i-7168) (by omega)
          rwa [show 2597180+361*(i-7168)=n by omega] at h

private theorem finite_23_0 (i : ℕ) (bound : i < 512) : IsRepresentable (9525+529*i) := by
  apply certified_run 9525 529 512 30 [
    0x18310c0051c0d0069f0100051c1900305110000a4490014705c012e40900027120002e442002bd080004942e0030509000824290031104000734360001d11000c140a001c100000f14260023706c0085421001fb09c006d40d000290fc04db402001c10ac00ac415002090b0004640100ab3050007ec12000810ec0c914210023707c0006c39003c503c01a7c0e000870dc0051c0100ad102c002043500183010008dc190045f0cc0051c25007110100003c31003b903c00194290001b0bc006d4060013b0200033c1e0010d00c0198c11002430a00033c1d0069f050004ec0a0067b040004ec05000b904c034a40a,
    0x2af304c0082439000931900dc8c19001c103001ae402001c1100008542d00209170026ac160020912c00af41d001250100046442018ab05c004ec52001c109c008dc2d018e707c004345d0050905c0060c0e0031112c008841d001c101c025bc06002bd0ec00c142e0001b16c007ec250031d04c002045900f930000060c06001cd00c02c34120000f160065ac050018313002d24290012509c0088411036b703c04df4010112508c062ac2e004c100000434350011907c008542a001c102000f143d0454d03c00464290011910c00c742d00a6b04c007040a0224703c002e44d001fb02000b2412001830dc00ac425,
    0x10770800aac40510a0d030014541d0151d0700adac150070d02c00af42e001471c00142462002c90a0008245d0031d05000024760119d07c007ec22000871cc0dbcc3d0030502c00734460454d1500c9141a004b516c062ac12004c10bc007ec36003050cc0049435001190d000c4412001c10ec00b2416000c51bc012d40200119160007342d001771a0008546a002bd06c1c2a4260021501004c641200125140008dc2a0001d1b001b5436002150a000464060022105c00c1461022fb03c000046a00cdd13004a4c45000291a000af45e0031d15c008dc06001b5160004644e006630ec008540a013b90100024c61,
    0x31d09c007341104a670bc0449472005151100060c6e001cd0c000c443e0071106003f0c360020920003d5c1a00fc312000734290585504000ac47500237040007ec4d0012518c0007486001fb12c0130409037230b000af40d020e10fc014541a01ce31900abb422006b90b0026ac5e020e100c02c346a0022119c008dc0d001cd14c0145425002370e00e35402002bd1600085445001fb1cc01ae431001cd0cc1c3f42600305130008dc05001250204fb240a0130b000014544101ca70100085415033a10bc0000c7d0329906011924260012513c007042a02679073b09b43d000031ec062ac0e001fb15c00c741e,
    0x31d01c0279c5d02af30500dc8c49001c103c00c74320457b15c0145445000cf24000854910069f1bc00c146e00119250007ec5e0136d08c0073425002bd0300085462004b504c00af41e033a111c0060c750070d12000074950151d0dc00c444200d31080012d485005150fc04c648901f0b11c04a4c42003111100085431004b51e00acbc1a0070d190008548a0030514c0abcc010012503c00af4020012522c00c444502dcf0a000c44010e4cf15c01ae405002b11fc00c1481002bd20c0085416002370ac00704590051504c014241502675050008841907d150c0006d48604a6702c00c7421001c12000088446,
    0x151d1700e16c26002bd18c098846e0050925c03f0c750136d02000c143d0021503c00af41a004c11cc0cfa44502ab110000c149a00311180007340e0061101000024a5001c126c0ce5416002c9090012d46205e3d100014242d00b490602c6c47501e0919c00b246e003110dc00f1499002bd26000c745e0021527c06edc860070d0a00b7fc0900a6b0ac0678c0e001c11e0012d4560000328000ee499001b526000884760282f02c04ee42d011610fc008248d00fc31400000c9e026750c0007042600f570ec03f0c1e0709d0ec004943d0030503c08184150022116000c4406027f306c0c91419004c112c007046e,
    0x31d0300abcc4d001cd16c01ae466017792c000ac491002bd24000734ad0031113000b2469000292cc00ac4a602dff06005474a10b7dd10d1871c210061105000734790022100c773f471001fb2a0029ac0e019d70b000004b1001cd21c006d4a1002bd22c0051caa001472ac1c2743a0051524c01424860001d2bc00ac48a0b1b103000c440d0469b06004494860031d16007e44060031123c1f4540a071c70500142456002210dc013047201e0901000c149d005090900073459027f3110012d4360031d05c011f4a601e1b01c0bbbc02004c11fc0639c2d00b4901c06edc0a002b1270012d44a052250a01c51436,
    0x151d01015734210522502c0073485002bd0fc012d45900d292d000c447e0001b30000c443a0061124c0184435013b900c01424a2000092fc00434be002bd03c0060ca6002bd1c0008545d0192f060007eca500b490bc06fcc11058550dc00734b103d7705000c148e01341180078240d0469b1f000c148d0051505c20d440102af31bc0142495002c91fc0c914120070d0e000b242501e1b04c00854aa00b0d27004b3c2a0151d05c0a0bc0e002c90cc0b64c01001c11fc0051cad0031d020012d4550192306c00ac4a1006112200639c72001772cc00884a9001772d0007344d0709d0dda796c15004b502c062ac22] _ i bound
  decide +kernel

private theorem finite_23_512 (i : ℕ) (bound : i < 512) : IsRepresentable (280373+529*i) := by
  apply certified_run 280373 529 512 29 [
    0x277e1003ec9004025a98000704ad0063a62020251f42f1e87000824be0e13a37801cd1c4481485007d240600a12178061102802848c600c14ad0059233802bd2c40c9182803d5c090030664001c1284234d80e0ade475055620c002c9088011089000884260096a0e0271d1441c4084000af43d0063a37803111c4010a91601424960b1c605800cf3142e2880604db40e04072022070f014025a9300ddac99004425a005092e401108e000884a508b6e01803112a4015e8f00073486101160d8070d0a800e6900008845e0001e618006530800e094600af4bd004125f8031d0642f9c86000af426,
    0x259e19944ff03801889a000b248d0003a6b805091a82c71818008dcc10096a3e55d7905400e693600c449d0044237802212a83eb485011a6c4207c5611802211a80284830013044d051c61c001c12c416c983812c6c8100e1a5b87d15008018e94000464c60004e6981fe506402848c0018448608e9e080002934800e68d600c443d0096a2b85de906848388560ec84361986a238031118401888604fb24020826e2c001cd2880a8e84003d5c6200a2a1e00f930b4025a8200060cca032d61580d3126802609500073495006223f806633181f3385e007ecb900a123785e3d00800929700073496,
    0xe226400509084005c9c007f9446006224e004b5044015e9460142436032d639802373741c0987e00c741d0096a02009e711400e69901c9040d031ce18001fb2f4018e8560fb247e01f260d83db30b8204184e1020c41022c20580f5705813f987e0088485007720782cdf054107082000854d500e1a2e0030530401648000184495000526e01e1b2543e8a81001ae4be02a3a06002c9284133a8860d2741e003066c0835112401889500e04c020063a0e001c13241c278280acbc490394e0d802152e401049a000af47500a2a5f802c9028015e986289f44d0096a1a03299084009299600c4446,
    0x3f668004b508801109560e20435065321a0031d0e4015e9c001ae4b50039a6781f4904402848b00003cea0d05625801fb338035c860006d4e6072520f801c13480182990012d48e08dc6040031d0a42ef4856012d48d071022238c4303400e09b60142405004426f806110240df982e012d45e0060a6781e091f8018897600c747e005922f802c92c8015e956098843e05c8e0181fe50244cd6846008dcc900442360375f0d4015e97000f14de00276718011936400439c801c346500a12320375f054016481020e9476005921f804b52e41a4e8b600ee4de0556251833a10882ea68000006ce2,
    0x252661802210a401648b000884d50a6420b85e3d08800e09e00abcc3200a125601f490480f0484e01424550042a73801cd30822bd82e00494ed0041277802212c8028483648cfc2116fba02033a1168661a81601c346d057c61981bb715822bd8be07f9406006226a0020938801648f601304650333638011610f80fce81000854d60030675801cd2a801648e6012d4d510116318151d02819f48c6012d4c50063a56063b703810709000e3542e003067182eef2d801589d00b46c190565e1c0277130416ff87800af49506e4609810772582e52840012d40d0096a4f803112a8000d9d8012d466,
    0xa2a3e0901d2e80f2286e01454d6065321384fbf01401829d00b4241a03c12158119d05407c98be00c44dd0042a7b802373b801649060a56c320098242002c9128755c8b004df431006226b802153c41ee683600494e6004425600a6b3980cf183e04d04e2005925a001fb3940ccd8ce00c14ed12052178375f1d800fd9e800ee4f50325e05800053e41c9481600c749d0810600002093c8030888007824c10001e7c002bd02800e698001424c5006226f82aed0140ddb8e800af4a6027060c006b9044384e9a6177a4060059222020251d40260836065ac0903c12000907d1083e8a8d013fec01,
    0x96a5f8031d004010a9e60ade44d0063a27803112e807e194e0000506003068189a551040164940000a505056d61d802373f8157981800884ad0404a2407d69048028a81607824320096a12050af038028a8501c2741503cae00001fb3d863568060e89405003827a004c1288015e9f601c34460b23e19804b53080e538fe1c9ec290063a23858010e81310830004ed0100a2a6e005092c41f158be002f5010077207818e7194011b9f8018442d05bfe400050906400929e600001000024a7a002212c407ab9b800ee43d0046e71800cf3f4028497000884bd00c222f806b902829ba80607f940e,
    0x270630001fb3f40061a1e007ed090056283837951741ee68f600af4fe071023e002c90e441d28400809421027821e002211e8010aa000729c5100d7277acf732d4016495000884fe08af624033a122823c582e00ac50605c8e08004b522400e69d60f7344506e461d801c13c401648c60051d020325e318031d1c803089f000315060556229801b5428204186e01844ed08f1611813c1028005ca100ca647d0096a26026212884cd68a60c9141604cf21409aa90680284976083841508d36340022136403089e000734ce159ae180295b074016493017ce4250062267805151281c40820005dd02] _ i bound
  decide +kernel

private theorem finite_23_1024 (i : ℕ) (bound : i < 512) : IsRepresentable (551221+529*i) := by
  apply certified_run 551221 529 512 32 [
    0x177a40701c274e1006edcef0012d4b5024074840008850a00145443007e74960004ed1300b7fc46000c750823481cb9001c341c01573409000c743b000c44ee74ac3c13000b2471000af500001844450013047400738c8500fc74000142bc32011a6c430098848a00786c0400467402000075140171441100809444000b247500142504000b2509000b24900384a43500a38c1800f5dc1e0163f42000c9140d001424b7000c74e9008384132335440100060d0b0008840100ce8418001c34b60012d4c4004e0c360012d4080007ecf90014549f0012d492000b248b0004350e03fc748f017e343a01020c2400abb401000ee50c000854ea003ffc170065ac42,
    0xc7507000c4509016004d800051d1a02031c0800a38c0e000705130105cc310013046c020d44a100639c04000734f6016fbc0b00648cb500de6c27001304ce000af4dc00e13c2d000af4e3001424ee000c7484000c740202df74100007ed010012d48f000c74fa023cb400001304b601299c1b0007051100060d1700675c01000b240c007f94020014242b0012d4bd0012d48c0012d479007f941b0065ac210083841f01f6f42a0081842701c9042e00b37c080000011a00145440000af4f6000b24bc00648c6d00786cef00012d190e310c5b000c15110014248000145476000884e40004ed1602ef044300e3544e000885040289f449001ae41b001454fe,
    0x495170289f4110013051b000c44d50334c42c000c74a9000ee523001844e6000c749700021d260014249b009fcc2902e0c40c00e20429000735180064bc3200f734470012d46101c3c40300f8841d017ce44f0008850200b37c07000af4fd000c451700b8ec7d000b24e800aac4020013041400046521001424780004ed2200bcac100012d412009c7480000b251e0007051400060d150007051b00024d2100ca648c006fcc3d00033d1f00aac421012a8c3b000c44e100b37c97000c745500b8ec030014549200791417008184110003151f0384a449001c34f301ccf43e0018441c0004651a001c34e30424f46d0007ed180014545900639c070014244e,
    0x23f247f0012d4a201cc04200014246d0003152c0012d519001ae440001424c6001304a700cfd41900ce84339b79d47d02022c7b0064bc9500051d270000452d00f7340c051c6cee0078242c000af50e0013045c0163f46a000b24c301ad9c020006d52401fd8421000ee46b001ae455000855170007350a001304430164ac02019fbcf300b73c36001455080105cc7a001454df0012d42101f454980099e45a011a6c33001ae41a00e13c4f00e4a40601cc041702d7640a02022c5c01c71c21000c752400782405001c351000142506004f045700b64c45004e0c070008550500acbc2001573431000c15200012d47d00f5dc5b0008dd15000c151000809459,
    0x13044400fc743a007c2c4f000c74dd000b24dc0064bc2500786c1c00782409004efc630170ac4d000b24b80000153500e3542c00acbc550012d433000ac52500030d33000b251a0008252b0012d51e00ca640c000ac5310008dd1c000af51d0013042c001c34f100acbc3f00f73495003e4c4b000315320014543800ade425000ee454007f9432009fcc6f000b24f60177a42f007d2422036bb44b000f1426000855240008dd160004652b015eb416000b24fc0000a531006fcc6701f4541e020d442c00130512016004480080e40e00e04c2b01c90421000af528012c6c11000f140f018c0c36015eb4100018441e00ce845c026d44490012d508007e7405,
    0x639c03000ee53a00c91440001c3445001845070269543a0006d53b000c152e00088527000c451a0008dd2f001424e5000c7514000af51901cadc0c03ac344e00666c5001615431000c74900007350d0083843700fb2409007e749b011a6c01001454e7001304aa026aa413007b3c1900e2045c0014546a01c9ec1700b07c020141cc400007ed2d0289f46800021d3900678c3b00b37c1e001424100385f41e00142444000af521007f9400001ae41d004b3ce8001ae45a00130528000705360012d4e700e204a1001424a300ca64360007351f0008852a0014540300142435016004f400060d3600666c440013052d0013043c00184411000c44eb028b4406,
    0x9dc4670006d5410008552800bbbc190018451700dd7c0e02da041000c91475028bfc7000145452009fcc4f00b8ecb90008853f0099d44200f5dd0700ce846d000c74cc0064bca600b7fc1f0013050e00639c6801c3c40a03297c4702b44c5200c91497000c750200073528000ee43d0105cc4b0007ed3e01b9cc67000c450e0005dd40000c74e2007d240300e3540e00eb341f0004ed3e007c2c07007e740d0007352f0007ed3600b7fcdf013efc39000b24d70008dd350004653b0004353d00ade41f04c7b41200006d3f013efc0a00e35424000b24d10204741000abcc210014245f00e35401003ffc24000ee426001304af000b24f900ce840b000c4515,
    0xe2041701c71c5600142493000af525001424040014542a001c342004c7b416013efc030002e5490013042b00012d4a0098845c02031c3500b37c2c00acbc32009fcc33007d24390008254000033d4900648c48023f24410148947000ca645d00795c1300eb34610251dcc4004f0456000ac53f0330d4090008dd2c001304550012d4cf001454d1001ae4eb001c34d500b8ec0b01b06c2e00030d47015eb465001c340700a0bc560012d5100244947600ba0c3b001c341a001424880013047e000c74d400666c16007b3c1400782451000c750f02d6141200d24420007c2c32003ffc0300838441000ac533001844750104dc0b00043542001844db0115ec12] _ i bound
  decide +kernel

private theorem finite_23_1536 (i : ℕ) (bound : i < 512) : IsRepresentable (822069+529*i) := by
  apply certified_run 822069 529 512 30 [
    0x13c133c000455202dcf0fc0a29c9a01fe5050177a40a004b542c00c74fe067ef18c06fcc96027710801665c0a0388121001c34290c7551600142406018e7080105cc6d006b912c1a28c5a0008154000ac54a031410d00f734d6003b903c01454c2072410400fc744e0130b02c01424fa0000353c008dd42006b949c01424720ce7514001305360031d3fc26954da0050940c00b243605bef20c0ade4220070d3c001844650907d190012d4ba002c950c0729ce2006114b000c74f2002c94c00ec8415001835203648c450541d1e0121643e0192304000825410372305006fcc190009352c08094160022146001424ae,
    0x5091fc01454b10061114001424cd0a42115c170ac050151d46c241c415004c12fc0b73c060262106c104dc89006b94f00b7fcd501e5713001844d6004c115c008554903acd04004ee4320031147c0e3543a02be3030099e4fa05bef0400021d56002214ac00c454e01ca70600a38c1501e5715c0ca644e005093bc00f155104fbf09000885250010d550012d4f90384f41c0b8ec01001775400051d4d0013b55000c74c60014752c00ee5510c08705c20e940e0ca5f08c0184511005152cc013049d0030551c0dc8c35002c90a0008254d070f105c0aac40e067ef0501638c1a47bd92b001424120c08709c014552d,
    0x8fc911c266b4310051536c180d40e05c511fc00ee4990031d5000678c4102f2b3c0018455202b792201c3c43601bf326c00b2539057ad18001c343e01f4913c014254a083511402c6c411002bd4bc002055d03db307001ae4c608f4f24c0e3544903ec906007e746e0295b02c00b2511002c94a0012d54e003114b0012d50a00f930bc18c0c490070d0500f7340a033e90001020c110457b00c205ec6d0202521c0130485018e706c046742d02dff25c04efc21005150bc001955a006110000b07c1a0021555011d3c4e018e729c01844a608f4f04c014546208fc90a0004ed5902e3b02007b3c0e06bdf15c012d546,
    0x4b545c099e4a50070d4cc00c741e005092f001424a906303230065ac01004b53dc0130541002c944c013045e005092700e04c650070d1000e2044e00029590014543a0061106000c155e0277101c0060d5e003114a000b255d00f932001c904020001d58c0060d5a041730e013efcee019e30b0007353d01bf304000c4529002bd50c3297c09003b903c098841a005091c00130496053750b00b37c7d005153cc0ca64b6018e71600184412056750ec00c155d0a27d2d00ce8462013bf0d0241c4060031d470008855a0023755c0dc8c620591f100008dd460031d380018448e0021551000af53100509400018448d,
    0x32991900acbc0607d1508c01ae52d05bef0600de549d041370700678c61000815ac0082569004c13600033d6900509490014250202b2f0b0012d4cd05c5127001ae4291099116031ea42d0388111c00315690730112c01425160051501c01c3409003b92c00f73416020e109c0648c05038810ac0049565002155300abcc160901d0601686c0a033a11301ccbc3e094770701c8142e0018358c080942e0031158001454360462f0600130422004c11ec0639c02072b700c0b64cd60022150c00ee43d006110fc099d44a002c946c012d50e002375400184512071c7110008855e033f519001454810943b01c0060d61,
    0x1775c009fccb6059671101f5a4860d5710700088559038d508016004ee02f2b00c17294320023757c01ae47e026750b02e75431005093c00aac46a05de9010007ed660d7b10ec0c5045102aed14023cb402001775b0014544ef6d0b0800130461006b936c20324ce0d9230600b37c55002c95600082566003c51500ce5471019230d0002e56e059f9050018446a002b15ac01844b6004c14fc01304420592b0fc424f4d60012557c006d56a01f9d1c016fbc210107714c179240a131ed0cc00b2555002b15b00070562003c51ac1ce743d0a3b30800060d66055cd0a0401542d002c94d001c3419003c55a3a2e4c02,
    0x70d3fc384a4da01bf313c141cc09018e70e018cfc3e000c35dc1728c0201e1b00004efc36000cf5d00dd7c3a083a509c2695432113090400dc8c12020252a00130491092691800818511002155bc0051d7502af311c17ce485002215d017e3471006b916c014541e0050935c339d40102dcf01c008856d003b931c01ae511001cd5c00060d6a019e35200b7fc65000bd5d03b34c01006114d00f5dc0d01f490601c3c4050457b0e0013048a002bd5c0357140d006114bc0e3541a005095800666c39006110bc00315720051506c04ee409004c107c007057101e0921c28cec1a012cf4e0008556105c5104c018453e,
    0xb8d907001ae5290408317c098842e006b957000af552002215201216466068a30ccff3fc1605d4d3cc1de5c1a0a2d10dc1792451000c35f001ae49d059970c0164ac46073a904c15eb406013b91c001454190001b5f00fb24560ce7501c3fc74390709d56c013051e039290f001454b9000655ec294741e000bd5ec064bc06002215400130546001255bc359845a0469b11c01ae4a60f6ab14c0b64c36006b94000012d7a005095300678c3501f9d18c007ed72004c137c01ae4090051538c1638c9a0739d03c099e40607d691c001c3415094ef04c00ee482005092ac11a6c7a005154f02ef04090051544001c34d6] _ i bound
  decide +kernel

private theorem finite_23_2048 (i : ℕ) (bound : i < 512) : IsRepresentable (1092917+529*i) := by
  apply certified_run 1092917 529 512 27 [
    0x260a3e04b53ea52e2018666c1a13f9810379b138096a8993efc0100e6aee0611488096abd8ec844502609de2e3b238bc7a0197a4435a83886e5e3d14403f6ba00c754e00c1af62d090180a12bc081844901dcaff8d79269203a0000c15760260988031d4680562b98021d8109df8002675164af5a5d89fcc59035cace01fb5b9986a0d812d4350260a4e52251a6543229b32242503089fe2dff2780306bb803157d1c6a8b8784b0580c222401424e62c718b68fc916805929580ac57e141784601fb5f4096a74098845d234d87601c15c91e9e23814253d,
    0x39ce81e02375f4261627c4c244e009db1004b542432d6238e04c320f2b8a606112c46f36521ce743d159789006b90c8fcc60381304bd0260a0e02b1604fcca2400c4585319f8963d771f80c2265814557e2ef4938050948852b63a00c75353e8a8be1f9d0880442c180ac585011bb0605095e88c5e020ca64cd0cb58b602bd5e4710269a04fc22258d800591f0589f7e42403040e035c8c81bf30784cf2120bcac2200e6abe04b55240d72a40cbb45d1a4897819d70b8bbd2240e2049510128176ef50e4028ec2289f42e39ce81e33e90440d72680acbc21,
    0x3088fe01fb6345cee0a01c348e43a5836349110498160601c348d3878858c0c31f48d363780f14260e538b6acd70380a2a04041dc2222db8e0466b034042abdbaae41e00bbb1638130b8a44a180abb4690e17820031d4a535521006fcc3a00e6ae86f270f8063a998795c0219ca8b802bd6283c362f81c346e2f1e80e05151a506a265ad7645e15588701e092386282238aac422a862828010d628325e039ce74262df78800311564404a2601ae40d0260a88031d4891e9e6b977a4360fa48b826213040c229d8fb24051c2785728bd0a8bc7ab801844fd,
    0x661a85e1923058759a000b37c196da080817f1099af62040dc8c012f4881800c56448f622d81c341e47e49a84b1b014ff6a3da51dc526c91806a2ff0740e1a4000b25451f8e8ae0311584b94603812d5863ed78468fc9125203a181ccf4c51012846031d6246e460b80c45660092b186603219074a4400ee4de479682e2ab10740442c001ae4fe3fda898271d1c87b9a346a1b4164cac84806b95240982b0041dc21015eaf863032346ebe67a45b46e0158b0804c12e8f0960b8f5dc520df9806031d465484238008557d16ff8700611568a44a0c2df746e,
    0x25aa5f8d791280412c980825951ed987072050640d72600e3546e10129b004c14c869227d81c34ee03089383723038a15e1b898844e008cb281ca70347b9a3001c34dd1f15850023761547661e01ae54e2c008ae061142a00aa200ca641e0df98162cdf0f85bfe7e0cfa405141780065c70b473a229a6564850f0482605151c4046ec601454060284a6805153c564ee2f913e4260c9185013bf114039ab9818446d41d2848ce2d044036ac809ad4326b30a08051508809827800c75766b308082be32364f820596a4c7a035c8de20390083f3a39bb02406,
    0x3089b863031193552059c80c3913f98b0070d5e4b7de1b87824292f1e85e822f2b4ef2e120786c69519280e031d564063ac5b88940d0df9800070d4043fca998130556028aaf894ef1b8018acda40744d0284aae20250380e1a7d81454cd5ac281820e128496ae16080940a0ccd8a6031d0880e1a6d87d250d17238f005094c80e1a4d92c6c7102608de070d3c8817e1a18fcc7a0104b2e06b94e471aa2589ad42a22db840784b019203a3411d3c6a1f1084833a11e8057ac980c756e09df8a695a30180a1285813041d1c6a80827f3014078a35814545e,
    0x30882e05152c80276d21ce7426035c8fe7d15024021ad18a0bc0228398c6ca5f0d87b9a1401304362bd688e04c136535520c28b4405131083e1e1b05a648204240a45e39ce81e04c11280a129980ac5950188b2804c14e56d0285814540e390280872410e44fe61e1c71c51035c96e60350a40a2a8c01c34660386a9871c71d600aa1801c34ad00dab3804c10a84cf2038b37c8ae02a84e04b54c4039ac800ee4de0386ac802bd66403f6cfc0154562ed086805153847aee1601c348558ff8209a55008ff6a5035d7445030888e02096640e1a9d8130456,
    0x11bb4005152a80412d4007059e41178502b2f0b820ee1381ae43e035c95855cd1086532059c274b50188b4e57ad06a54324598fcca13bcb8a0a27d0c4f01e1f8184555015eb0e1f9d0a809820580c75450158b4f13090a40442bd94c845d00a3b5073a90e80592a991c7cb14045a4084a11680a12c592a8c290164b18903f214e56e1387b3c3240108b82b2f0580622cc014554667b88087d692e8979e0381844162ca881803116680d722181c349620b98162af35f9d61a259c71c420260ad803115e8024ad0080944138788480611608bbd2380145415] _ i bound
  decide +kernel

private theorem finite_23_2560 (i : ℕ) (bound : i < 512) : IsRepresentable (1363765+529*i) := by
  apply certified_run 1363765 529 512 32 [
    0x6db003d0c42a00145528023f24760163f42700eb341a001844d3000ee5ad0012d57c018cfc56018cfc3400e354ad0014253f0018457103aae40b0012d58d001ae49c00b8ec1d0250ec1400e3540600adac080005ddae016a4c2c00b07c92007e741f004e0c5d0177a43b000885a5011b8c2801a0ac15001c354b0014542d009fcc630014250900fb2433036bb52e0007359c0013045100f884500148943d0115ec43000885a9023f2410001844ae0402a4170178f4ca01c3c4a8020e941d0018447c012c6c56000c75a30018457e001c3514020e94320012d54b028f344500b91ca301ad9c0d01f5a44b000f142600021dab00aac47603030c7c01f454e5,
    0x1844ec02695422000705b300de547200aac4930014258900f7343b000b258d00b7fcf3018c0c160014556004a4443600666c68020d440a0014552001ce742600184557001304f90014257300142515011e2c1b011a6c0e000ac5a800130595001c35070014555a0164ac0400dd7caa01647c2b01a28d15001c34680014548e0014257700eb345902e364430014548d02e3647706874419001ae4480012d5a6007b3c30000c15aa01638c5f00aac442000c758f001ae4f2000ac5ab0099e419000315af000195b10150747b0002f5b1001304ac001844810118bc5703cf740d0014542404a2f4320007edaf000f15ad01f6bc3b03648c0e00675c27028cec01,
    0xce8427011b5c860008ddaf0014547e019fbc2b00b37c450012d53b00b37c0100648c13012d5c0d000885b8017ce45e000b25a700b73d150008dda7011b5c210012d54f0018449a0014543303021c3a0099e4b301f454210041dc2c01686c02001c35a4000c759101b06c0402664c39d10d74170012d5b100051db701c8144d01cc044f00729c0600a29c3f00f5dd99001ae40c00acbc650018450300060db10012d42c0167e452000025b701299c2a0175341c000735aa01a55c37001455ae016a4c7000024db60102fc9401638c69001c354f000f1482007e74030064bd7100af8c4000738c2d0012d55b0172940d0018458c001c356100f99c1c01c2742d,
    0x12d59f0177a45a001c340801af7ca9001304fc017a44020018451b020d441e0119ad9300795c36000af5b3000c759d0014256f00130481000c45a300882c82009ad4080115ec6600dc8c34000495b600729c0b03aae4010012d583001c340500786c63001c35020013042000648c0a018edc2b001425b200ce8473017684f600e3542f0018447906373418024edc29001425b4001c3589000705bb001c3476035324cf028c95220099e4a70012d54d0014559700aac4960013056b0013043500a0bc0300d274ea00ec84380013056601a28ce802c7fc85020fe41000b37c41000025bb000315ba0013044b00e89465001ae44c000315b9000b25a000666c01,
    0x33dc3000705ba020d4448001304c50007edb800b37c2e00648c2c0014549d00678c40000ac5c100145413009dc47e01638c080080943600ba0c8c02664c620005ddc0007e74210012d558000855bd018fcc5b03b0240202b35cb70005ddc2035324440242dc56000af5b00002f5c200abb403007c2c5500aac424001454fd0290849f0018442900145500020084960213d42c000855b100145460000c15be012164370014545100130450000205c1011c7d8b00678c2e000ac5c000b9dd410080e45f0594740a009fcc740007edba0065ac08011a6c4500b46c3700c50409000735bc0014256100675c7f000c15b6000855af01ad9d1e00e35403000735b5,
    0x1c80c430115ecc600ce542b00a38c1900cfd447000075c90157340000738c3200b42418013efc060104dc44001c358d0012d5bc00d27441001ae5600159d42d018224770207cc860000a5c8018c0c7901cc041c03b43c35001845a00008ddc201f5a4e70170ac86024c742b00e4a415001c341703361401028b44480012d58e00ce844f00dd7c2d000b25b8000495bd0014551401020c0e0012d59000145586000ee5c40013049a000b258303ef4c0a033f1437016b3c250018449b0240755d000885bf001ae4e9000495c302022c49096e34b0001c35120119ac47031ea40e000b259f0014559201638c14000af5a50543140c00e7444a000825c301f45415,
    0xac5cc0007edc60118bc640115ec29004e0c4b0402a43202673c1c001ae556001844d4028c9449044c24300083843e000465cc0007edbe001c3423000825c6000c15bf011a6c7d00b8ecc40014255600dd7cf80065ac0e00e3540001de5c1100f8ac1000f5dc5d001425a302b35caa00e3549c001455910178f42b00aac44a02b35c000018453900b73c2f0014543e0018455400678c550182240800882d51000f140f00060dc600e4a48b001c34a50079140301c71c3504a2f49000060dc20104dc1300145502001c34b3001c350601f5a43c01f5a49200795c0c00a29c62000495c7001c3479051a9418000af5a601686c08001844a20099e5a401ce743d,
    0x4edd3001304ca00130538000f14260406943400dd7c45001ae55800acbc01000f1454000705ca0102fc1f000c15ce0163f42c001ae51200675c0c0161544d0014544f00adac2d0099e40c0265640d03d0c40c017144320070bc1c000c75b601659c030240743100f99c6f00ade4050012d59c001c345a000465d000bcacc1013efc6001674c7d001ae41300dc8cba007914700014255a00d2443000666c020099e41800af8c66000045d00099d40d0013058c066be411004e0c9700b8ec5100dc8c23024854a9035d741800648c4a001844340178f42a000205cf001c345501ce740f001304d1009ad43c00b07c3900060dcb042e240a001455b000b7fd61] _ i bound
  decide +kernel

private theorem finite_23_3072 (i : ℕ) (bound : i < 512) : IsRepresentable (1634613+529*i) := by
  apply certified_run 1634613 529 512 28 [
    0x4a9b40c1f454414a05470266b4c604efc0b1ce74821638c9c018446e08094f800735b9012d58b01845ae2022c980ca646201844285bbd41e1c71c3300885d2012d56b0acbc590f99c2b01c34a242cd4200142575081840b0021dd604e0c4f1c71cd901c35947a4142201ae4d8416ac511638c4309c74090dc8c4401ae56616004e70678c250184443012d59e041dc202f44542014559b1ce74260b4240001ae5a16a1b4500142416244649c013043236bb4a000885ce014542c014540a32c4c2c0e894b600b25cf23d3c1601ae58811ec4251ce740f0ca64291c3c470241c48d,
    0xacbc1009ad40517a740817e34251ce740f01844b900855d83d3647e20fe4440051dd6014540001ae456105cc2801425712ef042301304e500c15d41a0ac0d12d5cef0e13c0919fbc5b16b3c7544c240309fcc72018456c01454f936bb42004e0c0a1ce745401ae5c1249a4402f2f41e01c351c330d43128b440009fcc6a0b9dc2b00045da150743b46d548e0ce540c150747a07b3c3f01ae5c5014257c013058101c359801c3576341b4ac1f89c36079140c28f34d6014552c00c45b200b25c30060dd20ba0c4304e0c4600855cb00495cd01c359f00495d115eb42033f1455,
    0x2727c2300825e1012d5cb0b37c5a01ae56c014259201305a026954e51ce740f01ae459250ec2f0ade415081844301304f1006d5e03cf743e0f8ac432b35d0d1c51468149e42e079145081e2462178f4130fc742d0fb253701844310f73403012d585370f44c0d27532005dddc160047600495d401305524c7b45b15eb42d1c71c5815734010bbbc0c01305253657c2001ae5920f5dcef0675c492cacc38bcd3c7d014553301ae50e2ef04144054452012d5b01ce742649f0404102fc451686c4c428e42514894b7388949201454bb15eb46600435dc0000ddd204fc770e8944d,
    0x208645700ac5e216fbd9f01c343628bfc1b01454ca09fcc77002e5e5369441f0b07c9600885d313efc9a00b25d401ae59a01c35300ce54a5216744701455ba1c3c4ab322947d0c50433416ac5e0f99c471ce743d00f140f04efc1d0051ddf0cfd41e86f84470f5dc25002e5e300c75be160046400f1499014551300c45de099e413304eca5018442b0dc8c2100b25dc250ec360ade4ab2f444860e3540701845da28b44684e3140d01ae4cf00705e214894580ec857d0a0bc2804e0c2501c358001304fe0cbb41f0f5dc2d0b8ec740cfd416204fc08079140d1de5cf701ae53e,
    0x18459f1ccf4a2428e40b1c9ec2a01844242c70ce563734a00abb43a012d5970acbc0d160046301844ad0678c38012d5a101ae5d000c45c61ce740f2d6141a28adc0400c15dd593242c4cba40a04efc0c01425b52b71c0352de43935ec51301454ee00b25d7115ec4e0882cc7012d59501425dc16fbc16401540314dd40e0b8ec281638c1513efc5c012d5de104dc3001c34622e0c4102446415289f42c1753431170ac0c0051de10675c4063734120060de408384250f99c1800b25a91728cac177a42d080e41707e74f101425833daac3a01ae467336145a01304cb018442e,
    0x65ac0001c34c11c2740008095111ce74c7175345a11c7c970cfa42e01ae43c385f411361642826954060184504011f5ed42a5c771cea435012d5870dc8cf63cf74082664c0a2577ceb01ae4620acbc0700495e60dd7ce03021c2d3d0c44b00c15e501455870dc8c7e006d5eb177a40d002e5ec0006ded104dc3407914314fc042c013055a00855e31638cd109fcc231fd847201455b801455152031c3b11a6c05008dddc19fbc1111b8cf301ae5723daac142736c59141cc28012d589578b4081c2748501c3484240747a164ac4409fcca924dec3b07e746a0051de700735cd,
    0xca646f00465f1081842c1f6f42d0e07ddb5bbd46a07b3c070f734350021df31971c06041dc1400ac5ed217c58c0e4a471098856301845952c7fc431c2745200c45cb008ddea012d5b40729c1e00825eb0cfa40d00825ec006d5f10b07c1f018443601425df687440a01305e001ae46538c840433f146901305d333614a600885d415eb4110e20578105ccb10e8945f0729cd6004edef01304e601c349701425b91a64c0720e948501845470ca64b901305c001c34c60b37c7b007edee11d3c6c23e2c011c3c43400b25e901845bb01455060ce842401425e201454e80af8cb1,
    0xb73c93008dded01305100f6cc7911ec457177a4291fae42801845863297c0001845815bbd41b1659c490d274041f45532013052b00705f6177a43c00c75d9119ac14148940600015f701c34521302c7c04e0c020a0bc330060df604e0c5f18c0c0901454cc0051df51ad9c3700885f5014548f3648c7d1c7b4182031c39008dde81299c5e0e354231e03c31115ec20083842901ae57820e94960f6cc68157341901c34181fae43e04e0cd000f15f20f5dc2f012d5ed1c5143c0b8ec05099e51434304a5018459744c242200855e000735ee013058400ee5f209c740b0145566] _ i bound
  decide +kernel

private theorem finite_23_3584 (i : ℕ) (bound : i < 512) : IsRepresentable (1905461+529*i) := by
  apply certified_run 1905461 529 512 28 [
    0x1020d430de540500ac5fb0b91c790ade404205ec350b8ec2c2ddf49d01ae4b4007edf601305ab079144100825f70678c150b37ca701ae46e1ce74c7014557a00f146b07e749d012d5a71020c95297fc1c36bb47e01ae54f01845d2000a5fb21284b6374e41c1647c4e00855e815734b574b042700315fa0678c2f32c4c491b9cc08165444904e0ccc01454dd0c5041800af5da099e43c00b25f6384a4570de6c3e0666c071ccf4150b37c6028eccb601c35c83b024860ec8494012d5b900c45d31299c6228bfce0161541a2d61410289f4361020c08178f4311f454181600465,
    0x20e949f15eb4d13aed4102ddf41501c35c70e4a41901425e0148955515074072b35c0d012d5a301ae51e01ae48701c34b90f8ac3717144450030e00177a4ca01c340007e7435180d46436a94691c274230c5041a0e3543f0de6c7d014559307d25e61f454140f7343a4cba4180ba0dc200045ff115ec161573450208bc09041dc4801ae4c20abcdcc0b37cc108184582e0c40a2df449009c740e89da47c00af5e901304fb1f994fd01455a71980c562e75413018444e17ce4a71f6f43100b25e00adac111c71cc30666c2d00885eb1f4548e23f242401844f2244945b3d4b445,
    0x31ab4341728ced3b0242001455a51929c3b01425a90fc745b12a8c110b64c03008ddfd1a37c5f0b8ec2901305ff00466010dd7c77005de02593246f01305c1142bc7f17e344e118bc28014559901425b017684ad01ae494240745a0c5040700c75de0738c480675c351728c7c142bc7211a6ce31cab43107e74db27be42600855ff2022c2501305eb0ce542501844e74a5c4021c7b42b0b37c3a09c7417065ac6e3d4b418594743e014553f17144720b8ec1400ee59627be40f0ca647101ae5f00030e01004ee00428e461160040301ae52e0aac4c300885e90031600080e49d,
    0x79147b0088602451643319fbc9a00885e4142bc4e0130573065ac121cba4240acbc7d49f045b0c504012f0841701ae5ea018458321d2c0200ac5ff1c9045100c75d3297fc9a00af6040051e0520fe4880aac5490aac478081847500c45fb01ae47d01305540666c7500c160300af5f600735ef0666c560675c940795c793021c48041dc2e2ef058000735fd428e44c01c354101c340b0729c791ce740f18c0c7e1659c0c00c15fe0e354a4099e405007edff0dd7c7a0aac43000826010e04c2c012d5a5014558c01ae47a16004132ddf46601c35ac33f14b23030c1c102fc41,
    0x1305a401ae48966be488003160d01425af1f6f401012d5e300c75cd01c35e7004ee0d16fbd1f1c275c6013055f28f34021b9cc0701c35b601455372673c0d32c4c6401ae4ad0d2743428c942a01c351301305ed19fbc10099e48e014557b0bcac6907e741401ae41904e0c27007ee0101425b70b73c460060e0401305c601ae42700c75ca0ec84431638c4201454ef17534c117a443036d04350de54030b91c3e0f7340801425d50678c5000ee60900b25f301305e6041dc0b2c9dc1e014550828bcc92116dc53004960a01c34f83648c1a0fb24570a0bc4e0ce54e811ec406,
    0x738c401f5a4090e4a420240fc1a0b37cbb0f8ac0512c6c27150742d004960c000021200466100ce848614895270c504161ce746b008860501426070ca64aa0809537171446620e941700af60201ae55001ae49e008de000b07c060dd7ca400b260e0b07c7801ae49201305a8018457d00c160c041dc0d01844f31ce74261c71c3b385f4090cfa4200acbc5200ac6071299cbd0085608099e40117a742f200840a0060e0c24c746e01455cc007060a416ac3f1647c19018446c115360909dc410018451d11e2c500033e0d01c3448177a41d0b8ec2b208bc0e0130558242dc51,
    0x240742c0fb240a01ae5e3338b43e240a41c28adc1e35ec42301c34e526d44840de5415330d41300c45fe11a6c0b1cba51201ae508008261501455ff0ca644201455a01020c490a29c3b00466122df74881af7c12018442c00706112022c1424dec4a172947f7f5748a200842301ae5de00856040ce85790ce842b0791471244945f0e4a422099d4900b425291020c1344c254a018460023d3d6a15eb49c013059101455c3041dcb13297c43353246a0e894f0516a43e01ae44f01844ea0ca64080738cc100736040cfa47a018445b1c8141e041dc08178f5720acbce7160043e,
    0x1425ef065aca6177a42b01844ed0cbb417018444936bb4331638c114ac547c0eb348a0130438012d60e23e04570ca6552401548b265642d243cd5038c840101844f000af5fd424f46433dc41201305e80e04c010adac3001ae591241f4100021e191737c0b01c35f90786dcc4fc044d006d6170abb4650ce84684d0e44627be40f0738c0e01845ab23f24750b46c73178f47900af5fb2e754354069464012d5d100076180b37cb13297d700a38cd64ccf4eb428e4f6012d60f01455d201425cb0ca647d0f7341f01c34c901425bb7bbe44601c342723d3d050729c670082616] _ i bound
  decide +kernel

private theorem finite_23_4096 (i : ℕ) (bound : i < 512) : IsRepresentable (2176309+529*i) := by
  apply certified_run 2176309 529 512 28 [
    0xb8ec100070619018452b0f7346d1ce740f1cab40228b44700e744451ccf42f01ae5a2012d61301ae40e00b25e717294810060e171ce743d01ae55f1b06ce601845c0013056e1c5148f14c84520ce54000049615687455401455110184570006d61d00af6070e04c0e31ab41309fcc61008de100030e1d171440020d441d23cb4341ce74991a55c2701845d51665c030dd7d3d0e3551b163f44e004ee1b1cba40a01455e300c461544d74341a28c4620d44201b06c0a4c7b46c012d5c100c75f32970c2100af60f1c2746a013059b49f047d01ae4df0088601099e43f2ddf4b5,
    0x17a44a428b452a26564902736c4a23f2407004962227be46b4cf94d61677c7304e0c4d00f162004efc2a2db548f0a0bc1e1ce75231fae4050b73c30006d622207ccff01ae5c6102fc7b17a441100ee6201f5a50e17e3417119acb601845f8006d61e01c34342e4b541118bc0c01844e50678c130e3543201ae458115ec89118bc7b82e841d01ae59b04efc3201844af159d4b1007061b1020c1916fbcab0130582099e4e401c347e18c0c003b34cdd005de1f008561501ae5cc249a4f9007061801844cd002e61f1c3c4590acbc64216742d07c2c480ca643a01c35e001305b5,
    0x1ae58c01ae41126564281e03cea000a627424f43a018456b01305852727c1309fcd8d169340b27be43d04e0c1801455b2241c410161542d014260c0021e2600af61319fbd1a01ae5ff018445100c46030000626007ee2301845a924494400bcac39004962417a4449099e4df160050d0ade4943cf7451018443811b5c19593242700c461220d4413070bc21002e624008de16385f44827be4261638cbb1ce7499008561b00ac61d167e4ff59474021c7b4101bbad4a0d2741401ae5ba2577c07018455e01844f742cd54a1728c2f0b07c3a01305471f5a54901ae5c031d541e,
    0x213d41f5c68412212848011b8c7a004ee2b241c41a12c6c8c3ef4c9200c7624471440a1c9ec040b37c0a20d4437105ccd5149e45301455361de5c0314894a1180d50001c35dd389e45c013061a17e340301c346504efc4315eb45a01ae543541c42e11ec43f0145531014551b3b2c50e003162701c35e10ec844801ae58e09ad4331020c15212840b00ac626014555c115ed8615eb42b01ae6161f5a417118bc4509c743301845fd2ef34070088622405440801c349d00c4604265640201425c0243cc311a0ac00013058a28cec340bbbc89250ec1818cfc05276740b0184485,
    0x28b448c01425d201426280e7446e4c7b44f32f1c05008de2c0882d5127be4543ac344a0f88473083849604efc080033e2e2400c2c385f43e4d0e41f1f6bc960738c140051e2a1c80c280aac40600c46231c5141e20e942c0bbbc1628b44ab01846151ce750c0b4240d00c76181c80c421302c20104dc1d0e8941000c460d01844bc008de1e01844c0148940e00c46170b8ec060dd7c2f0acbd2a0729c783021c1e3b61c47012d5dd4e3142f541c4314c90400005de2a0051e2815eb5711020c771de5c013021cd3000022c177a41301844965bbd414105cd4501ae4601f89c02,
    0x1ae4cc175341101c350328b44450b37c4b0b37c152400ca7018456d008562f007362200016330aac4021a37c2b11d3c3501c34d31c275861a0ac930f8843a1c814c001425d6008562c74b048a2656408018452d008de30018447a3297c2f177a50e012d5df1302c6e00886280d2743e00c762c0af8c2d0b7fd94014558d1f455a7008de2e18cfc2701c353e96e346b178f4522031c443361495008861401c355914c8498115ec211f4543c018441a1af7c0420084060cbb4740ca642296e34540678c010184527178f4210033e2f013057e2919c0b0fb240223d3c173684c22,
    0x28bfc2000c7619007ee2f0142626007361f2ef04020b73c17163f415012d5f40051e360a38c2f1ce742601455840f5dd9516fbc470073635593243f01c35f101ae5f314894151971c3811b8c4e16fbc270f7340500af62c00b260101ae5a01cdac591ce740f3d0c4321638c0700af62e01845af2736c0d1674c3f339d4c515eb44f2673ca5004663001c34251ad9c0323f2489148948b01ae59e0f5dc0b01455b12db54000c5040a0b64c2300af63101ae54028adc6a01ae5d40ce545901845d824edc2123f24a700c75f90003e340818422116dc482970c45041dd070085626,
    0xa56ca33d75419160040017e344d01c35ff0b46c35018458b1c9042515eb40c008862a20d447300b25fe2f0541701306022d6150b14dd52501c3524362b45a150740b00c761d007ee38373947a0aac414014562e0dd7c2001ae58101425f8013061e3297cd8177a41201455580678c81012d61c004363901ae530213d415169344701305a20ce843300c461e018444f0f5dc361c2740b1ce743d00ee63717145610f8ac67240742d0085627041dccd05de63709fcc09007ee2b46ff42a01ae60300c1635359842712c6c4601844131971cc9012d6241ccbc0e00c7610304ec42] _ i bound
  decide +kernel

private theorem finite_23_4608 (i : ℕ) (bound : i < 512) : IsRepresentable (2447157+529*i) := by
  apply certified_run 2447157 529 512 28 [
    0x1305a70b73c2d008563b0de543218c0c7b0cfd4220678cd70b46c4215eb4370bcad562022c04006d63e27be45401844aa014260b008263d341e48c1c9ec0607b3c3401c34b6014559f004663a1677c9c1489515007ee332d6144a4a834280c50402007063c18edc353aae41801c341d07c2d5001844d2018452801ae5ed24074ff160041a0049638141cc4207b3c1300b26111f5a4330738cb911a6d1b008263a204fc8701455c601846341ccf42949f04130ce841e402a42f336146101ae4c34e314350fc7437007ee361ce746b01425ed28adc1b01844a101305f30dd7cb1,
    0x546d4ac1ad9c2d4c7b5880b91c8a27be40f2400c1e1ad9c070060e411a37c300bbbc0d00af62b1507456115ec1b070bc4500c76031a28c322e4b4244b5244101ae4bb2b35c4a81f748c01ae52100c1640012d61500af62f0130571115ec2400c763e28bfc0800856391fd84100e89436004963f177a43100c762823cb47d0a29c38289f5112f084530acbc311ce740f01425fa09c74d30184625163f42f1ce74821f4543007b3c5201ae4f40ce84810de546c0aac4511638c1b163f40215eb4d0359842d0006e4007914d52f6e4484b3d44d4fff4040809636018461b0cbb42e,
    0x2b71c3301305d200c16432b62c09001964701305da0f5dc5c018455d1ce7454012d621007063b2ef046601844ef1c904190145628018453d00ac644105cc660678c04013060e3aed42400206463030c1701426162f085040cfa43a012d5fb115342601ae407018460a11e2c771c274461c9ec80627443217144eb4264415339d45c1299c351600508384a47d0051e4038c841200b261b008563e1020d3b04e0c0507b3d9744c245d00c163f01844ca01ae47b27be42616fbc58012d5e90adac471ce743d51a943f00b2639385f473336141e008de3b1a0ac75330d403012d5fd,
    0xbbbc0074da42935985300abb4111020c381f454192736c571299c2201c34f401845a10aac40717e342e0060e4801c356a17e345801ae415516a4747a4158a3d364a80006e4a4c7b4070666c7e01c35100dd7c911b9cc03012d5f1341e42b004ee4900af63f018461a013064023cb49e384a47c002e649355c4081929c3927be454373952201c351b1c3c57d0d2742f170ac160142643007363601305e7014260a59324f8177a58d2c70c23250ec0601c345b23cb44e0021e480aac51d1728c0c2008405003164701ae45a20e945089da45e1665c7b16fbc3500c7638006d646,
    0x4efc100d2446933b2438118bc1a11b5c1811d3c0e2400d6701c3535240a447079140e157344835984950acbc28012d6220e744230b91c7101c34e701c36390f6cc340dd7c391677c58171442226564c30de545a1638c700ade4425c114b301426352cacc0b0e3548901ae4a0099d41e2031c7300c464a541c5fb00ac64500c16441c71c5501ae5700ec842e002e64c1f994aa2071413241f415213d45f1647c250acbc2713efc320441e4b01ae54a00826481ad9cca1ce740f31d54110eb3428178f44e018463f177a49a081840701c354601c341f2af6c15a57c42300b2635,
    0x2c70c63400646a1ce7523018452515b24040b37ce51728cec42c3c420b4242b008564218c0c9f08184021fed4771c27449178f43023cb40e0085644404542a31d540b01305ae1ce74542e8a4b90e13c070b64c02177a44728fbc1d01846100aac401216744c14dd41223cb468018451e241c4e4102fd761c71d34297fcc90795c28115ed55321440000f164e09c741c289f442008de4f008864d00af64c3ac34d1000a650148947e0cfa4140142629018452000ee64e007364436d040901844e300c463e04e0c9300c76123b61cd4164ac3a0ade4d400736410f99c0c012d61e,
    0x254ac730f8ad165c2942b401544e5c6848c20324790ce8460250ecb1531d4070a0bc1d2f6e4cb31e0c0a204742701c34112ef041300c165500466542919d560e4a40000c762d014556f2db54211ce746b141cd42169349c54704410060e540007655384a4440a56c9500c7643182241d17a443731ab45100b2633008de491638dc811e2c65428e45890e841501455af19fbc06369441b1ce742601ae5cf1665c4501ae61b1299c1101845bc0ec84020666c1f1299c29240754c01455ea240a4181ce74f520d4467304bc36149e408014263e1ce740f0d274291a0ac5711a6c21,
    0x3d0c434012d6191686d2f1299c4a23cb487000a65a01845f30de547a00856571ce748274ef44b3aed43e4ada4070c5045604e0c2c1c3c42e1c2752c20fe41a00ee62001c340618fcc88163f43a3b414030009e5901ae5b70b07c3611a6c2f01845361ce745423f247a14c848800c762e3bbf444426443109ad417070bcb936a2c1b2ef04121de5c5c20e94551980c63099d44a2022c3f19fbc593675c287f6c401289f40074da4b636fa41f09dc47236bb40b0675c6a01844cc180d41a01ae5ab01c345d362b42f4b3d43128bfc0401305be1737c2801ae6227a4145300c464d] _ i bound
  decide +kernel

private theorem finite_23_5120 (i : ℕ) (bound : i < 512) : IsRepresentable (2718005+529*i) := by
  apply certified_run 2718005 529 512 32 [
    0x73657004e0c160006d65b0289f5fd0014262c00b8ec75013efc17074ef48e01ce740f01f5a41a018224a0074ef48d0115ecdb001845b10170ac87001ae50d0012d6470240748101ad9c2f00ba0c1a0018458f0207144a00c5048f032c4c3201f99414001426320008565b001305cd04a5c4ac001845d101ce746b002b46590014560400a29c2d00c5048c00cbb4a501299c2b01bc9c25023f244802c9dc5100b37c2000145652000c464801489455000c464f00f734890159d440012f3c31001c34770014558a0551ac34239d6c8900b91c1802031c05024c7438001c35c6016fbc3000dd7c1d00fc75180240740600a0bcbb020d4401000c761300bbbc71,
    0x1ad9c000014262a000c46530164ac1a023f248c00b4241d01c7b50b0530841d001c355400cbb4420012d63300a29c090671240c02928c150170ac1c001ae41e001305f402e364190014264003d4b4350334c494015b242a016154200265642e024075ec00b07c7d0244648801f4553500b8ec0b001ae4c1001c34c0011b8c72018c0c23020324a20384a5100008565600b9dc7b0388941a01638c4c01ccbc02028f345f00aac5ee04a054000006d65d0013062c032d3c3501299c2700f6cc5200fb249c01b9cc7d001ae41000675c39028bccfb00051e5e0007365801ce7426000b264400060e5d0008864800e7453604b5249f0157341a004e0c4c0002e65e,
    0x289f41c0004966101ce74b0001456560083842400b91cae00ade4130007065e009ad48b001ae4790149e418011b8c6900f99dd801c9ec250245e4530161540d03ac348703de6c0600060e6401bbac69001ae597009dc4a900130430001845e5012c6c300178f47204cba45001a55c2900b8ec48001ae429035ec41300060e62018c0c10000c4641042cd43002ef041d033b241c001c3649016b3c0c000c465601ce7454001ae58202970c34001ae595000886570240749a000c4658021e1c410004665f03021cfd001305b800818412014894240007065a01020c67001ae5dd00f734140389e41900b37c2f00b64c3a0007065c000af649028adc1703648c02,
    0x1c344701f5a40101728c2400003e6900a0bc3b01fd84120007066301792425024c74b70149e549031e0c1f01b06c09017144d4057b54190004ee670384a40500145614007c2c9d0546d4e3019fbc0901ce740f0018450102c9dc5c00b8ec21000f15c400cfd40a011c7c1f0265644d03ac349402022c5e001ae64b000f16650245b424007b3c0d0160048b001c34f600f99c08001c365900003e670007365d00eb340700acbc06000c464b000ee665001305d401953c35001305d802cacc02020d44d7031d5401038dd41b001c343e00cbb404000c763a0007ee5c009c742e027be40f00acbc4d001c34700169342d001c34a40593246a009c7460000c165d,
    0x8de6300046669012f3c3f044d74150013060f001ae641028bfc5c01ce7426001c35cc0006d66a01ce74b001c5146d00073664036a944a00006e6c0171441501971da0036d050900bcac240a06640501f454371c73949d00fc745300738c52001845bf0006d6690012d623049f05c502d61477001455a2709d5493001ae5cd0013065c040a84120182246801ce743d01647c78024dec95000c766801c5145d009ad41800dd7c160269547b000466660177a4940001966a00f6cc2c0002066a0141cc0000e89411001c34400217c4360014560c0171449a0164ac8c0012d64500d274070160051100fb2468018cfc5a01c814270002e66900dd7c1c01299d21,
    0x330d4ac004e0c2d01a37c4f0175345501de5c1b00145639020e9458028b44360012d66c001455f90041dd5f009ad46101ad9c580164ac550244640802df7425000c1664020d44710105cc3402b71c290240a4d400678d2500cfa43000cfd40501600497013fec06000c76630389e45501a37ceb0175350a017a44130014263d028bfc1302ddf4a903aae433009fcc3900142647001ae4a202df7423001ae446023e2c430402a41102928d440008266d0007ee6800b37c750012d65b001c362d001ae62c024074c902919ccf001c34be01ce7454001c35b200729c070013062500fb24170007ee6600678c140362b4dd01a0ac1b0000266d0004ee6c0012d635,
    0x1c80c030177a509021674330116dcc905c1143400184622001305bb05c2949d00738c93000c167201c80c4401a28c9a001ae5dc05c3e43a001ae418001426150639d4040200843900678c240018463e02031c5800e04d2e026954a000024e7201020ce302928c5d03d4b448001c34fe0216749401929c8e00f5dc170008266e00af8c90017294290385f4580002f6720008de6b042e24190018450801674c62028ecc030204fc1d004efc4403d3648500b07c1801615432023cb413001845ce01cea41700e4a40a0ad1d47b018c0cf901659c4b0336144206a45438001ae42501677c13013efc7d8b6724400321444e000af66f012a8c0e0289f41b027be426,
    0x12d5c4003ac352200f73410009dc44e00a0bc2b033a0431017294c3028cec5104c7b47f024dec06028adc14016154e502b35d780099d4d1000b26500245e43602cacc000249a4610014267303684c49011ec41c01cab409009ad4340289f46d042cd43f0008866905986428000436760102fc0b04c90449049f05080164ace101020c1003de6c1600e4a42304db8c09001c345702928cb5004e0c7c001c358602d614a400088659001ae62b053084350898341c00024e75001ae40801bbacb2027be454020fe44100adac1f00f7342d03021c5b000c764a0165458303429c41023f241f00de6c2d0115ec3405c114ee01af7ca800142621001ae5330007365e] _ i bound
  decide +kernel

private theorem finite_23_5632 (i : ℕ) (bound : i < 512) : IsRepresentable (2988853+529*i) := by
  apply certified_run 2988853 529 512 31 [
    0x308c5e001cd9a80b7de1781bbac1900000cf60031d9a419a62080519440604cd682e0d4c90281216e57813efc1a00092ce81671522808106160018457e01597866084a1164003f737801ae44e0777e9ae02b7908805a122780b37c1201f8e8f8038d5348095461200e13c0a032538100cfc50a407aee1b804efc12000fdce60901d124202a249818cfc6900386bf8000299e440f12298182240d00284cce02cdf29811f9209859c544e00188cae05a1b07824f823001659c520593b9000070d6e400a2ae800738c1900049cf0013bf19419d921580a38c3200260c180070d4a8120fa18011d3dca00284c2e0b585108052b656001ae66e,
    0x1471820039d1064226ba24027be42602ca883e084a11a400e1af58289f425003869f816f4910405b9e3780b8ec39076698560733d0e8101161b801c3675027df8e00b92d0480d8362f80b37d9a001dccf807e271941b0ca2d8013065e052e1840cc8a34180042b3981ce74260a934808006b96a8004433c0000767d015979e60808b2f4183de0a00ba0c290035cac807e6508800d720181ce74f504045866006115c41810e6f8159d446039ce81e090b70540b8a2380148944e0341582603d7711818f520d829324ad02ca886e02e3b1140042b3d811b5c9104cc9806033f51881986a2000cfd42d02ccbc36004b58c80a6ea3d8012d666,
    0x260c0e0b1c31d80028f3f800b265500e5381002e3b2380bbd29c000c767e059b3986037950380e40a05801ae506039ce8a8033951e8126f61b80b37c11051928280cc030d800c22a98373959d038e3890004b59a804e3a100297fc01000e6cfe094ef0580a44a15813efc0903901896207890040096b3981ce742600061d000a27d0a80b8a24181674c3a020b9836072e90440018b4001929c01051798a009c9f11806f2a23811b8c0a0571f81607205048065da2804cba45e039ce81e0061194417782380546d406000e6cd8003119c4003f73b81665c4100f2b9e6019e33580e55a298253bc290035cb780b9d51c4076422d801ae62e,
    0x32e382005997018003833d83b43c29041a88d82d0b90440b8a2818a06642d01d1282813fa912408dae420635e40e0d16686e0e1291440e73a3580cbb416039ce8a80592b3340096b3403657c7a02e2882e0eab90c40e6d61b826564ce00e718200070d708003073f81302c690209b83019a513081acc28d8116dc310e960858039d10c41a7663780fb2435047c08f8052253840e73a5800051e820035ca280ce8112803d9e2f8207143600cf18360c12f17800e1b15827be42605bee83e02e4705800e1ae98099e6520173b8360f43100800a1311832d3c710258d8c602aed1d4145fe5f85bff47d0015ece8056c91080057b3d80051e81,
    0xf77068280739d2080063b2c0180d555084c88380379b078040c28a00fc742e094888180ffc51641e7ba098013063d003869a8138c52c82e2823d828adc020035ccee05073198134aa10001455bd000e0cfe03d770140c8d62380f6cc21060439460070d868272da0c00b37c7904ece80e03d77138296f2040141cc010035ca5805ca50080c1122181c274060015ecd806e731541a0da258121640e0488c80e0cbc71f4000134387f5748e0f50087e05bef25400443418012d66d0b2e28b80952b318003f742018edc0a02c9595600215a0800a2b0c016a4c7201baf80003d771580505e1780729c3900110cde0b7dd0283369a0181f5a53d,
    0x2041800003119c809f7e1a001c366d7a2d58d0005099c400e1a6d80ce540500284ce801f0b07405d063201fae4250028aba80070d644000074601299c320593b866034910e80a83a018172940e06a64808189d120405b9e560241f40d00ccd8600b9d52a80ab9a998165444505d1488809029088033c61b8450143500f85840140bb03405a36020405440d04dd28480b58522400e1ac800738c12035b38a6002c99e800e1b0801ce7426039ce98e0070d8c406922298002f68a00164cfe0277106824f827582ccac2901777816083a50e81c2fa61801c34dd0d11283e2bea10a805e560a000ac686039ce81e006b95e40963606001c3625,
    0x23d889e16ffd2040cfde1f81638d9900308abe041731b80098341801c346600386a9802cdf3981582e1f801c355501ebb8560b92d02400e1aad801846560231788605f390c816bb2140205ec1900386a3e002219e800d72a9801426660025ac8800221a080b59e1a000b266e039ce8a805bef0141a04aa581ce74de0028aca8004b5a240e4060a001305e50138e8980739d2640f01e0b8b0a74a6093e09ce00003a381991251801ae4d501f8e8280835130400e1a900008568d00386988004c18040693a058119ac3902d0d8560070d6081074a1403657ca102e1596603ec90e80be723c086f840502b648fe0b7dd0e40a6420401c2740d,
    0x28a82802d093f81b0ca6000bbbc7a0755c83e001c1a4400563480161544602b6484e002bda040fa2b418305ac3900260c780739d2080a0e61e00729c3200182d1e00209a4409f7e0a001ae4fd02e6f8960b6d510400a2b1d811d3c1201d128581015108800e1acd816a4ca900386b380070d5883dfea1d8163f425047a7966002c99a4135522d801ae5fe0025acde001c1a2419ee23000e3554600308b9e0739d2640063b3001cc042e03bcb83007d150c80e65e360170aca2025ab8e6006b9868005634580f99c4a0513eaa80f6ab1b80817e2e00b8ec61058ff8a6006b93c8072524400e13c2a019f491e002c9a2407aee138012d65d] _ i bound
  decide +kernel

private theorem finite_23_6144 (i : ℕ) (bound : i < 512) : IsRepresentable (3259701+529*i) := by
  apply certified_run 3259701 529 512 30 [
    0x1da5c007368a00509a0028adc0905acf6ac179243a006b942c118bc91055cd0700184559066030bc0bcacd9002bda5001c345907e6510001c356501f0b04c0b46c2d001c1a2c0004696058e316036b1c0e005099ec01ae4cd001b5a5017ce53104a6727c0e4a47502cdf16c11a6c8e0fbd305c01426750d3b304011a6c8d002219ec0f5dc3a0474f12c00886810031da0011a6ca201ca708c00c169200237a3c204744d0e17d25c01c363a003b9a4c119ac3202aed020178f40205da10ac170acba05e9123c0b8ec2e059df01c207cc121704513c0ce54210739d2c036a2c39071c70ac3648c5e099ad0a0164ac01,
    0x31da30359846900215a4001c362602d091404fea4020acd721c1c3c415067ef1c017684490db411201659c0a004b59dc115ec8e004c1a400e8942e005152100ade44100221a0023f242d050af02c141ccb50a2d10cc012d696046d70401020cbd0522526c014269509ef903c04efd5e00119a6023e2c41019e304012d5c660f3dd0c07f84405019d722c01ae5e90e2250ec01845ae001b5a5c3b34c461e9050400b64c890c74702c241c419145a900c242dc42295f10d0007368207f6102c01c363e058011bc0a56c2501ecf2f02d61436004c1950265646a09d9d12004efc290199b5e024074d2139c108c013064d,
    0xd8ad0502ef34790952b47c1ce74260051525c44c2469013bf29c635e41609ef903c09c7411026b539c013065500125a70240743a04fbf09c1659c91036b72c00f8842a006b956c01ae5450739d03c254ac1500215a6c1020c12083f94d01f5a40a138c500c11a6d6a0013ba6c018458909b5108c2446416002219fc0b37c0d087872500bcac09146511701638c25002c9a2c191ac22005158b04ccf4421093d08027be43d041734e054704320051510c2400c02083a511000af689006119c028b44650050997c18cfc35004c18cc0a56c410c78300c4b134320e27910c0130676006b9470178f4010522506c18c0c12,
    0x59513901c274621011558c11e2c2a10b0f1e014dd46a09a5506c0af8c3218f7113c01c35890d06d14001c34b500509a5c251dc5e02cdf35c0dd7c42055cd1100ce5452072ad00000c768d0051585c3de6d150ecb114c1953c01004b5a50014569905ca510c2b8fc3a059970e0115ec1e077970303297c52005158bc15734121a22514000af6860739d8dc014562a0b7d164c4006406000b9a7c384a4ca05a1b1102b05c1a00311a3c3dd7c2e004c18c0148940d131ed09d1ef64321fe5904001ae4f60271d0500c504060051590001ae61e0a4c925c0738c66002c9a40002e69e09ef91501f6f44a000cfa701753526,
    0x4b597c1ccf4391093d1a001ae60e04b1b0e00184699059511c000c469d07d151dc17144f10907112c012d68d03795000014566a00311a4009c74a6040830c000856a2002b1a6c33224060478b0e00eb341902e3b09c004eea20070d49c1b06c2d047b11a00abb4020379b0602b35d0503dcd10c01c351d00209a7c26e940a0daed18001426960b585070338b409019e33702022c9209ef9150178f4710ce7522c180d40602dff92c00496a10592b05c149e40e0282f3c001ae63a0c22b210008269e056c9032de5ec6e001cda602022c11069933cc0a29c1d02cdf17c00c766603e2b160007369109ef91ac01c3656,
    0xd6b505c3648cbd02e8305012d5c6a070f101c3739451000cfa9c0acbd720c7470c01f5a402020e116c006d6a60eefd0502e3640100311a8023f240500011a9c2407469037950302e4b4160d6b50fc899844a053210a01f5a5050eab90bc2e4b52a084a1180471459d03141080384a439165c57a004efce2001cda5c2970c1d006b940c00076a603d771a01600491151c10cc01ae6660b7dd07001c35aa0a27d0ec141cc19041371e009dc44a0ca490a02022c91002c9a1027be4820720323c24074950d66119036d04210709d14c4a0540d006b97b042e243202d931d01f4542d002bda702d6167a0802106c01c35ee,
    0x6f2700c334c43205f3904c20e946600215a701cadc45052253c04fc040e0051591c006d6a903dcd0ec305dc5a00611a5c00ac6a202b6b0dc11a6c8100305a7c1a37c56090b70bc7bbe405004b5a9c208642a006116ec428e416050af0cc424f44a0c0c32d017924150392905000af6a106b671b004efc711005525c3ef4c160736b39000c169e02e3b12c12d5cb504fbf01c160045d0282f04c213d46a0f4310001647ce9083a519c16fbcae0b7dd14001ae56608f4f080013068a032ed04063734960277111028f35120a325180304ec22052792bc11a6c0602d093700dd7c490267968c20714590784b01c0675c81,
    0x413728c2b05c36006b944c2f4446d001c1ab0bc5f4320061164017ce4360ad130c00e4a479005157eecaad4011a1d101c172942100305aac17144550051587c0f884110b77d2e0687443607d6905016fbda508fc9420008869607dbd0d01c27412133e502c7069425052250fc01ae5e2045b70f068f240607e650b01020c0d006b96cc26aa46e02d090c001846010ed05020243cc8104a6708c01c34c203acd0ac01ae565006b96bc00f16aa0f81311c28b44b6002c9a301c904420061168cbec34250070d93c0b64c4e06bdf070013066d0a2f35c000ee6aa0061190027be426059f913c00af6a91651d26012f3c21] _ i bound
  decide +kernel

private theorem finite_23_6656 (i : ℕ) (bound : i < 512) : IsRepresentable (3530549+529*i) := by
  apply certified_run 3530549 529 512 29 [
    0xe1aca127c11483451888014568d5d9e20f86eeb1d44892b1000b269e1a0da4388f2d1040308ca001ae53e05e56340cc3508842ce8600000eb100d72b6131ed22842f89063d3645e07026258070d944010ad601f5a53500c230785cdf0342ca89561ce74261203a021375b0140386b4600ac6ad0057b4b8f6ab0d84e6da48018458657d422e00215a84673a83020474ce126f6398271d2282fc68463b34c590e73a078733d1e8035ccd601426a6059be09883f9004a63a8f027be4f500d732e072051080001d5e2b35c51009830e04137218018ed06170acf908c5e6c01ce32d423a781800736a5,
    0x514e380916d1e8234d89e00736a600e1a8e0cf71004485b82e359840e11e5a32004b5aa45de084001456260e73a2a06bdf0382c7e9a0013062e0c76e798733d1a80386b3028bfc6a0a6ea03833e91a42c718582568cd205a1245820e11880386bb033dc42d11e5a0a00237ab81baf81813feca100a1353850af01885469060a56c2a00d73038859d0a41bcd80e178f48d122323b88fc9004773b80801306660a44a0f899ad0a80e7188e0e13c010c94e899fd5d284519d85e244641e005934f84aa3078384e92023d3c610e73a86002c9a0840458c8013067d226ba1385a4d06813b88b04197c41,
    0x514e01890293e476589901ce743d00e1a96100a900809df80e1fd84660096b4f8709d08825ab91e49f041d1706232005159e4345181819fbd0200c22f7867ef0b40260ca601c361600a2b4385a4d3047bcd86e01ae56d163867180611984768789e013069516656f584083a94166f82e0f8ac51039c6100acd70183f329b61ce742604ee21a004c1a084d2a9f601306ad005934a092150081c098080b37d0a00c231380009ad80308c502ccac9100e1ac2001b5ac8713c8160d244250e73a078727b0b8e05488663f144e07c56400c087474652f83e0fb244d00c22ce055cd144028ac6604efc91,
    0x2783438b68108825e783e007eeb90b1c615900a90a82c719ae1ce743d19cea06033e9068384e82024c74a5005935a082190644838830160041d0b7de500070d8641ee684000b26ad0e73a2a004b5a280284d66374e445005635b8b7d1004519d82813fec4a1045e0d8eea9624683699620d440d03d9e4191f451882b3a8202022c59265d20a0b1c3054035cb90014267e00c22ff840bf174168d83e0021eb90277e2403e21308425097601846a60096b5a040835982c9589e17684050b2560596ef50a82cb383801ae61d0e73a078a2b76741471a3e385f48d1d96216052250643fb08f027be426,
    0xe73a078031dac451689d000af6a61acc2160780f0b82c9592e17e34652e1f21a0c16b2342f1e8a000886b65f7520604ffb0f84a3b84e74b053e1c44a2e0709d0041f64950182247d00e1ac383db30780ccd8581971c61437c21380221ae84da88201647c690a4f20b80509a2400c1d6e00c46ae04d6a040532122816848980e4a42e1b58e2d89cdb01431f98d81c8144e148ce6185e910c422db9a832a6c490028f5d801c1ac8028acf7575e46a228de29801fbad83fdaa004c7b415003835a08f8b1380e53878359840500d72fe07d150244aef87e2d614e50039b56050af2780260cd009c7415,
    0x2933203802c9ac864288761f995152a57a1e006b95a88a028500184676090b20b8739d2080f6783e384a43e00a2b2f85bef4d4384e84011a6c0116b0a4200311ae83fb09463f21c0a0709e3400147af83901a0e1c3c40e04ee202004b5a6881508160729c1900e1aea11cf9008345188e2727c4206ebe4002d090149d5e8665c6844d0e55a2785e49048000ed8000c46ad13df207a260d008406494000736be0b8561d8d06d124395bc781ce742606ebe098dc3d0481ee68700b9dc0a0672a1e0ad8b17800e6d6663dc47e3e13a0a0379b1b4010ad7604efc1a0d1be0580509a4485468100184605,
    0x57b5a00611964028ace609dc4350b7de44152bd468168d96e0ce541605a121c0b7dd068133ab8617144c6144fa3a105ab01481509201693405503320e03141194160f88823d3cba000536205de9a88408e8e00f8841e005934e083510c43e8a986701540e2161e4d872412041ce881000c76950e73a2a091254886b608560a38c7a44c1a0b804c1ae427fd8ae3297d320810621803c5b042e6f8e81020c0a039c62580183af81c27898012d68e067d21600215b08018ed7601845a60063b5f803b9b046c2c9f627be43d0826ec1a26613440260c7607b3c6a106a20b84b1b1382cef85800006c2,
    0xc230204fbf2182cb382800b26be001276405de9964b30c8301c274560759a020466b058a3d08407bbe49d0e73a07852250a47de9818334c44e00e1afb8051584413b8986142bc290fa2a7a00515a68661a936251dca10021b63913091c40cf193e09c740607e3a3a00311ae40110d7617294951094227840832343e8a87601456351acc356040bf0f8390193800706be0fad24781ce32741a488901f5a4562dffa1b8739d26484c887635ec446041c206004c1ae8025ad6000c16be00a2b1200177b141f8e8361489435132b20208f2d1681ee6816c5d142e3fa2a2b80093b142a0ea300a0bc01] _ i bound
  decide +kernel

private theorem finite_23_7168 (i : ℕ) (bound : i < 494) : IsRepresentable (3801397+529*i) := by
  apply certified_run 3801397 529 494 28 [
    0x83844c01306311c3c40b014563e0abb513578b41114895900a38ca1002f6cb374e43101c362823e2c19266b41f54704a2118bc1c4b434161ce740f7a9541a01c35a80b46c49305ac085971419182243026d444d149e41c00b26a9213d4201737c1911c7c980738c3e0af8c671f5a41e3b43c10121640a3409403083852e1af7c58250ec65014561b018468604efc332df74b9148950033b243604efc0b1729422012d6a300736c634304641ce749901306a8150745511d3c181c80c25541c458012d69d401541400b26a13021c3400c76ae752e4ac1c71c05424f4fb1677c02,
    0xaf6b786f84017bfd4780738c1a00886bc28bfc55406940832d3c1117924b7504cc6d17144731c5144501ae6240666c5500c46bb1737c922e8a44c4a2f4390adac140a0bc09148952c178f5190a29c0c473e4364b91504007eec60ade4db27be426362b41c01426ca13fec47240742e0de545b157344a4b13473175341e248545f0a56c3e40154a80f8840e013064716fbc060a56c841020c3a5c2940c204fd0e00c16cb01c354d3b43c030f5dcd61ce7568525141d0678d0b00736ca207140b245b40d304bc0038894da01426830a38c4a0024ecb00706c2012d6a04093405,
    0x16fbc33240fced34ecc3436d044e3297c7811c7c6524464033675c121ce74c7191ac4611b5c2f4dd6c2a0abb42301845d97f6c4730006ed112d5c4301c368900826d001845cd013068f083842136bb5bb2928c721299c733bc7c4d21d2c04a59145d7a564a40b07c250a56c9700c76bd5497437639d4091f6bcd4242dc2900026d01638c3501306b3160049601c35c701ae58a01456a3007eeca1020c280ade439160042000af6ce332242701c35ca2736caf0e13c5a00436cf23f246100736bb355c4357a414ac0f7348a0738cd401c35a5549a42400496c92031c1709ad40a,
    0x36d049701c35d112c6c0416004550cfd42414dd4110adac4c1ad9c1200c769c012d6d128b441b00886bd002e6d4102fc150adac2c119ac0223cb46c2736c560003ed4160047e31d1c0817924490ade40323d3ce107c2c8301ae5892664c2f1728c0a09ad420014268111d3c1c38dd4063db9c131ce748201ae5f80678c3900206d300856ca0e744202f05416240a40c157342901456b00b46c0a00826cf1ce75511c81460164ac723fc741c12164121ce746b63dc40d1638c181f45462389e473a9994063b34c300729c46164ad0401426bd01ae5e4289f4d200b26c3004eed1,
    0x3baa41700b26b9341e44b006d6d517e3404007eece339d52b1f4542501c363414dd48920e942b1ce75ad01ae6541a28d6e01456d000c76d500466d4004eed60729cef68894161c3c46c1b9cc3e0f99c7c07c2c011020c2041b5c5d01846580675c2901456441bc9c1501c358b5bbd46d0f5dc000033ed60ec848820d441e01ae57c3b9dc1e8e99460163f4950051ed3012d6ca00886c31b9cc1901ae64f00af6c90f5dd6cbec34f635ec44711ec4224c7b40301ae6c620e9437330d4ba018467b164ac211a64c1323e2ccd405442829325f50dd7cf82d76452006d6d30abb42a,
    0x3021c402656432251dc7416fbc390666c0b504ccae013065b0a56cf100466d70a29c0d1c3c4b30bbbc3a20d443f2e4b4021c7b4437bfd4150f8845f01426c20f5dc841ce742600af6d4007eed5014269001ae6864c7b43f00c16d2244942801306464ccf42f00886c20c504640666c02178f587250ecb601c35400060ed91ce740f01c3552245e4431638c21330d59400c76a10af8cb401c355e2022c0835984093b34cdc115ec4227be40f0678c76161547000886be00c46cc1ce75510675c3c1659d1241b5c2344d745a24494980678c8a01426ac014269928cecec008ded2,
    0x13068c0bbbc2d0b64c7f14c84761ce745411a6c6e68744880678c02370f45c01c35810e8940327be42624074075bfc42101845d30bcac520de6c3001ae5d924dec4f359844514dd41401ae5a2007eed701ae675182241f1980c361ce74b033f146d01846074fea41a200845b178f47e0e7445f20e94c11cba4600678c690060edb4030469157340b266b45e0fc743c09dc47120fe4280a29c49178f4a44c9041928c940311e2cc22568c5317a7481289f420504cc1a01c35d718c0c4e24edd9c2c70d221c2742c1a28c4d00706d33d0c4560cbb41f0f5dc151929c0c3532416,
    0x27be46b2b05c3a1020cd80729c0500436e009dc475018460c01c3611a0664481c274b6249a43700736d9167e40801ae5c600496dc11b8c360051edf2df747e7f845043f4ec352b44c77013069601c36bf2e3651a1299ce44b13416002e6df1953c0e0dd7c07242dc7136bb42c00706da322944b7f575a63f21c080f884091af7c172b35c921af7cc301426c9339d5036a994064fc041715b240a1e12c9c1299c31] _ i bound
  decide +kernel

/-- Every integer above 9314 congruent to 3 modulo 529 is represented. -/
theorem class_529 (n : ℕ) (large : 9314<n) (cl : n%529=3) : IsRepresentable n := by
  by_cases tail : 4062720 ≤ n
  · apply square_divisor_tail n 23 4 (by decide) (by decide) (by decide) tail
    change 529 ∣ 120*n+169
    omega
  have low : 9525 ≤ n := by omega
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' low).mp (show 9525 ≡ n [MOD 529] by change 3=n%529; exact cl.symm)
  have eq : n=9525+529*i := by omega
  have last : i < 7662 := by omega
  by_cases h3584 : i < 3584
  · by_cases h1536 : i < 1536
    · by_cases h512 : i < 512
      · have h := finite_23_0 (i-0) (by omega)
        rwa [show 9525+529*(i-0)=n by omega] at h
      · by_cases h1024 : i < 1024
        · have h := finite_23_512 (i-512) (by omega)
          rwa [show 280373+529*(i-512)=n by omega] at h
        · have h := finite_23_1024 (i-1024) (by omega)
          rwa [show 551221+529*(i-1024)=n by omega] at h
    · by_cases h2560 : i < 2560
      · by_cases h2048 : i < 2048
        · have h := finite_23_1536 (i-1536) (by omega)
          rwa [show 822069+529*(i-1536)=n by omega] at h
        · have h := finite_23_2048 (i-2048) (by omega)
          rwa [show 1092917+529*(i-2048)=n by omega] at h
      · by_cases h3072 : i < 3072
        · have h := finite_23_2560 (i-2560) (by omega)
          rwa [show 1363765+529*(i-2560)=n by omega] at h
        · have h := finite_23_3072 (i-3072) (by omega)
          rwa [show 1634613+529*(i-3072)=n by omega] at h
  · by_cases h5632 : i < 5632
    · by_cases h4608 : i < 4608
      · by_cases h4096 : i < 4096
        · have h := finite_23_3584 (i-3584) (by omega)
          rwa [show 1905461+529*(i-3584)=n by omega] at h
        · have h := finite_23_4096 (i-4096) (by omega)
          rwa [show 2176309+529*(i-4096)=n by omega] at h
      · by_cases h5120 : i < 5120
        · have h := finite_23_4608 (i-4608) (by omega)
          rwa [show 2447157+529*(i-4608)=n by omega] at h
        · have h := finite_23_5120 (i-5120) (by omega)
          rwa [show 2718005+529*(i-5120)=n by omega] at h
    · by_cases h6656 : i < 6656
      · by_cases h6144 : i < 6144
        · have h := finite_23_5632 (i-5632) (by omega)
          rwa [show 2988853+529*(i-5632)=n by omega] at h
        · have h := finite_23_6144 (i-6144) (by omega)
          rwa [show 3259701+529*(i-6144)=n by omega] at h
      · by_cases h7168 : i < 7168
        · have h := finite_23_6656 (i-6656) (by omega)
          rwa [show 3530549+529*(i-6656)=n by omega] at h
        · have h := finite_23_7168 (i-7168) (by omega)
          rwa [show 3801397+529*(i-7168)=n by omega] at h

end PracticalPolygonal

namespace OMA.R_oeis_a373634_R2
open OMA.S_oeis_a373634

/-- The squarefree-discriminant case. -/
def H1 : Prop := ∀ n : ℕ, 9314<n → Squarefree (120*n+169) → IsRepresentable n

/-- Nonsquarefree discriminants outside the five complete progressions,
whose square divisors d² with d ≥ 11 all exceed the proved size range. -/
def H2 : Prop := ∀ n : ℕ, 9314<n → ¬ Squarefree (120*n+169) →
  n%121≠48 → n%169≠0 → n%289≠1 → n%361≠146 → n%529≠3 →
  (∀ d : ℕ, 11 ≤ d → d^2 ∣ 120*n+169 → n<30*d^4) → IsRepresentable n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373634.main := by
  intro simple repeated
  refine ⟨⟨by decide,PracticalPolygonal.endpoint_9314⟩,?_⟩
  intro n exc
  by_contra! large
  apply exc.2
  by_cases sq : Squarefree (120*n+169)
  · exact simple n large sq
  by_cases c₁ : n%121=48
  · exact PracticalPolygonal.class_121 n large c₁
  by_cases c₂ : n%169=0
  · exact PracticalPolygonal.class_169 n large c₂
  by_cases c₃ : n%289=1
  · exact PracticalPolygonal.class_289 n large c₃
  by_cases c₄ : n%361=146
  · exact PracticalPolygonal.class_361 n large c₄
  by_cases c₅ : n%529=3
  · exact PracticalPolygonal.class_529 n large c₅
  by_cases hits : ∃ d : ℕ, 11 ≤ d ∧ d^2 ∣ 120*n+169 ∧ 30*d^4 ≤ n
  · obtain ⟨d,hd,divides,bound⟩ := hits
    exact PracticalPolygonal.square_range n d hd bound divides
  apply repeated n large sq c₁ c₂ c₃ c₄ c₅
  intro d hd divides
  exact lt_of_not_ge (fun h => hits ⟨d,hd,divides,h⟩)

end OMA.R_oeis_a373634_R2
