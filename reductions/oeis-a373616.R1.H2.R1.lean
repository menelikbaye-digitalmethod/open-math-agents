import OMAReductions.R_oeis_a373616_R1

/-!
# Sums of practical numbers and ordinary polygonal numbers

Every integer above 1612172 in 441 residue classes modulo 4095 has a
practical-plus-13-gonal representation. The residue calculation works
from the proposed last exception onward. A separate prime-block argument
shows that the full exceptional set has natural density zero.

The density argument applies to all odd numbers of sides s ≥ 5 and all
s ≥ 6 congruent to 2 modulo 4. It uses only positive ordinary indices or
index zero. A modulus with a sufficiently large divisor sum and a local
preimage of a quadratic produces a practical remainder after binary scaling.

Conjecture: Somu and Tran, Journal of Integer Sequences 27 (2024), 24.5.1,
https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.html .
-/

namespace PracticalQuadratic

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

end PracticalQuadratic

/- The complete-divisor and product lemmas are adapted from @timzbinden08-afk,
proofs/oeis-a373421.R1.H2.R1.H1.lean, under the upstream Apache-2.0 license.
Margenstern's product lemma is also Lemma 4 in Somu and Tran (2024). -/
namespace PracticalQuadratic
open OMA.S_oeis_a373616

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
  have hr : N % n < n := Nat.mod_lt _ hn0
  have hq : N / n < m := (Nat.div_lt_iff_lt_mul hn0).mpr hN
  obtain ⟨R, hR, hRs⟩ := practical_subsetSum_sigma hm (N := N % n) (by omega)
  obtain ⟨Q, hQ, hQs⟩ := hm.2 (N / n) hq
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
  have eq : m=0 := by omega
  exact ⟨∅,Finset.empty_subset _,by simp [eq]⟩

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

end PracticalQuadratic

namespace PracticalQuadratic
open OMA.S_oeis_a373616

/-- One odd divisor with a large enough divisor sum and a polynomial preimage
is sufficient to represent every large integer in the same residue class. -/
theorem abundant_progression (Q : ℕ → ℕ) (C : ℕ) (cp : 0<C) (growth : ∀ u, Q u ≤ C*u^2)
    (compatible : ∀ m u v : ℕ, u ≡ v [MOD m] → Q u ≡ Q v [MOD m])
    (binary : ∀ a n : ℕ, ∃ u : ℕ, Q u ≡ n [MOD 2^a])
    (D : ℕ) (pos : 0 < D) (odd : Nat.Coprime 2 D)
    (abundant : (4*C)*D ≤ ∑ d ∈ D.divisors, d) (n : ℕ)
    (large : (C*D^2)*4^D ≤ n) (v : ℕ) (root : Q v ≡ n [MOD D]) :
    ∃ y k : ℕ, IsPractical y ∧ y+Q k=n := by
  let B := C*D^2
  let a := Nat.log 4 (n/B)
  have bp : 0<B := by dsimp [B]; positivity
  have L : 4^D ≤ n/B := (Nat.le_div_iff_mul_le bp).mpr (by simpa only [B,Nat.mul_comm] using large)
  have le := Nat.le_log_of_pow_le (by decide : 1<4) L
  change D ≤ a at le
  have qp : 0 < n/B := (pow_pos (by decide : 0<4) D).trans_le L
  have low := (Nat.le_div_iff_mul_le bp).mp (Nat.pow_log_le_self 4 qp.ne')
  have high := (Nat.div_lt_iff_lt_mul bp).mp (Nat.lt_pow_succ_log_self (by decide : 1<4) (n/B))
  change 4^a*B ≤ n at low
  change n < 4^(a+1)*B at high
  let t := 2^a*D
  have tp : 0<t := by dsimp [t]; positivity
  have sc : 4^a=(2^a)^2 := by rw [← pow_mul, Nat.mul_comm a 2, pow_mul]; rfl
  rw [sc] at low
  rw [pow_succ,sc] at high
  have tlo : C*t^2 ≤ n := by dsimp [t,B] at *; nlinarith only [low]
  have thi : n ≤ (4*C)*t^2 := by dsimp [t,B] at *; nlinarith only [high]
  obtain ⟨u,hu⟩ := binary a n
  let : NeZero (2^a*D) := ⟨tp.ne'⟩
  obtain ⟨k,kl,kh⟩ := lift_congruence Q compatible (2^a) D u v n (by positivity) pos (odd.pow_left a) hu root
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
  have base := practical_two_pow a
  have sigma := Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self _ base.1.ne')
  have ap : 0<2^a := by positivity
  have enough : D≤2^a := le.trans (Nat.lt_pow_self (by decide : 1<2)).le
  have pract : IsPractical t := practical_mul base pos (by omega)
  have big := sigma_mul_lower (2^a) D ap pos
  have dilate := Nat.mul_le_mul_left (2^a) abundant
  have tsig : (4*C)*t ≤ ∑ d ∈ t.divisors,d := by dsimp [t]; nlinarith only [big,dilate]
  have product := Nat.mul_le_mul_left t tsig
  have bound : y ≤ ∑ d ∈ t.divisors,d := Nat.le_of_mul_le_mul_left (by nlinarith only [eq,thi,product,Nat.zero_le (Q k)]) tp
  exact ⟨t*y,k,practical_mul pract yp (by omega),eq⟩

end PracticalQuadratic

namespace PracticalQuadratic
open OMA.S_oeis_a373616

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

end PracticalQuadratic

namespace PracticalQuadratic
open OMA.S_oeis_a373616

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

end PracticalQuadratic

namespace PracticalQuadratic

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

end PracticalQuadratic

namespace PracticalQuadratic
open OMA.S_oeis_a373616

/-- Independently of an earlier modulus, a block of fresh primes rules out
at least a fifth of all residue classes as large exceptional integers. -/
theorem block_sieve (Q : ℕ → ℕ) (C : ℕ) (cp : 0<C) (growth : ∀ u, Q u ≤ C*u^2)
    (compatible : ∀ m u v : ℕ, u ≡ v [MOD m] → Q u ≡ Q v [MOD m])
    (binary : ∀ a n : ℕ, ∃ u : ℕ, Q u ≡ n [MOD 2^a])
    (K : ℕ) (images : ∀ p : ℕ, p.Prime → K ≤ p → ∃ A : Finset (ZMod p),
      2*p ≤ 5*A.card ∧ ∀ v ∈ A, ∃ u : ℕ, (Q u : ZMod p)=v)
    (E : ℕ → Prop) (cover : ∀ u y : ℕ, IsPractical y → ¬ E (y+Q u))
    (R : ℕ) (rp : 0<R) :
    ∃ M C : ℕ, ∃ bad : Finset (ZMod M), 0<M ∧ R.Coprime M ∧
      5*bad.card ≤ 4*M ∧ ∀ n : ℕ, C ≤ n → E n → (n:ZMod M) ∈ bad := by
  classical
  obtain ⟨s,hs,mass⟩ := large_prime_block (max (R+1) (max 3 K)) (40*C)
  have prime (p : ℕ) (hp : p ∈ s) := (hs p hp).1
  have high (p : ℕ) (hp : p ∈ s) : K ≤ p := (le_max_right 3 K).trans ((le_max_right ..).trans (hs p hp).2)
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
  have enough : 5*((4*C:ℕ):ℝ) ≤ ∑ p ∈ s, 1/(p:ℝ) := by push_cast at mass ⊢; linarith
  obtain ⟨G,card,class_data⟩ := block_score Q K (4*C) (by positivity) images s (fun p h => ⟨prime p h,high p h⟩) enough
  change M ≤ 5*G.card at card
  refine ⟨M,C*M^2*4^M,Gᶜ,mp,safe,?_,?_⟩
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
    have odd : Nat.Coprime 2 D := Nat.Coprime.prod_right (fun p h =>
      (Nat.coprime_primes Nat.prime_two (prime p (sub h))).mpr (by have := (hs p (sub h)).2; omega))
    have sig := reciprocal_divisors D dp T selected
    have gain := mul_le_mul_of_nonneg_left weight (by positivity : (0:ℝ)≤D)
    have abundance : (4*C)*D ≤ ∑ d ∈ D.divisors,d := by
      exact_mod_cast (show ((4*C:ℕ):ℝ)*D ≤ (↑(∑ d ∈ D.divisors,d):ℝ) by linarith [mul_comm (D:ℝ) ((4*C:ℕ):ℝ)])
    obtain ⟨u,root⟩ := roots_for_product Q compatible T n (fun p h => prime p (sub h)) (fun p h => by
      obtain ⟨k,hit⟩ := lifts p h
      rw [ZMod.val_natCast] at hit
      exact ⟨k,hit.trans ((Nat.mod_modEq ..).of_dvd ((selected p h).trans divides))⟩)
    have threshold : C*D^2*4^D ≤ n := by
      apply le_trans _ large
      gcongr
      decide
    obtain ⟨y,k,pr,h⟩ := abundant_progression Q C cp growth compatible binary D dp odd abundance n threshold u root
    exact cover k y pr (h.symm ▸ fail)

end PracticalQuadratic

namespace PracticalQuadratic
open OMA.S_oeis_a373616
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

/-- The exceptional set in A373616 has natural density zero. Here the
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

end PracticalQuadratic

namespace PracticalQuadratic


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

end PracticalQuadratic

namespace PracticalQuadratic

/-- Every target is attained modulo any power of eleven. -/
theorem root_eleven (a n : ℕ) : ∃ u : ℕ, u*(22*u-9) ≡ n [MOD 11^a] := by
  let M := 11^a
  have : NeZero M := ⟨by dsimp [M]; positivity⟩
  let f (x : ZMod M) := x*(22*x-9)
  have inj : Function.Injective f := by
    intro x y eq
    let z : ℤ := 22*((x+y).val:ℤ)-9
    have cop : IsCoprime z 11 := ⟨6,5-12*((x+y).val:ℤ),by dsimp [z]; ring⟩
    have unit := (ZMod.coe_int_isUnit_iff_isCoprime z M).mpr
      (show IsCoprime z (M:ℤ) by dsimp [M]; exact_mod_cast cop.pow_right (n:=a)).symm
    have cz : (z : ZMod M)=22*(x+y)-9 := by dsimp [z]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [cz] at unit
    apply unit.mul_left_cancel
    dsimp [f] at eq
    linear_combination eq
  obtain ⟨x,eq⟩ := Finite.surjective_of_injective inj (n : ZMod M)
  refine ⟨x.val,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  change ((x.val*(22*x.val-9):ℕ) : ZMod M)=n
  rw [cast_polynomial 22 9 (by decide),ZMod.natCast_zmod_val]
  exact eq


theorem thirteen_even (x : ℕ) : (2*x)*(11*(2*x)-9)/2=x*(22*x-9) := by
  rw [show 11*(2*x)=22*x by ring, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0<2)]

end PracticalQuadratic

namespace PracticalQuadratic
open OMA.S_oeis_a373616
open Classical

/-- A congruence-preserving sequence bounded by Ck² gives density one
after addition of practical numbers if it covers every residue modulo
powers of two and at least two fifths of the residues at all large primes. -/
theorem sequence_density (Q : ℕ → ℕ) (C : ℕ) (cp : 0<C) (growth : ∀ k, Q k ≤ C*k^2)
    (compatible : ∀ m u v : ℕ, u ≡ v [MOD m] → Q u ≡ Q v [MOD m])
    (binary : ∀ a n : ℕ, ∃ u : ℕ, Q u ≡ n [MOD 2^a])
    (K : ℕ) (images : ∀ p : ℕ, p.Prime → K ≤ p → ∃ A : Finset (ZMod p),
      2*p ≤ 5*A.card ∧ ∀ v ∈ A, ∃ u : ℕ, (Q u : ZMod p)=v)
    (E : ℕ → Prop) (cover : ∀ u y : ℕ, IsPractical y → ¬ E (y+Q u)) :
    Filter.Tendsto (fun x : ℕ => ((((Finset.range x).filter E).card : ℝ)/(x:ℝ))) Filter.atTop (nhds 0) :=
  exceptions_density_zero E (block_sieve Q C cp growth compatible binary K images E cover)

/-- Any quadratic u(Au−B) with a positive even leading coefficient and
an odd B ≤ A satisfies the hypotheses of the prime-block sieve. -/
theorem quadratic_density (A B : ℕ) (lead : 0<A) (le : B≤A) (evenA : Even A) (oddB : Odd B)
    (E : ℕ → Prop) (cover : ∀ u y : ℕ, IsPractical y → ¬ E (y+u*(A*u-B))) :
    Filter.Tendsto (fun x : ℕ => ((((Finset.range x).filter E).card : ℝ)/(x:ℝ))) Filter.atTop (nhds 0) := by
  apply sequence_density (fun u => u*(A*u-B)) A lead _ (polynomial_compatible A B le)
    (root_binary A B le evenA oddB) (max 5 (A+1)) (quadratic_images A B lead le) E cover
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

/-- The exceptional set from the OEIS statement for thirteen sides. -/
theorem thirteen_density : Filter.Tendsto (fun X : ℕ =>
    ((((Finset.range X).filter (fun n => n ∈ S)).card : ℝ)/(X:ℝ))) Filter.atTop (nhds 0) := by
  apply quadratic_density 22 9 (by decide) (by decide) (by decide) (by decide)
  intro k y pr exc
  exact exc.2 ⟨y,2*k,pr,by rw [thirteen_even]⟩

end PracticalQuadratic

namespace PracticalQuadratic
open OMA.S_oeis_a373616

/-- Each marked endpoint b covers all starting positions h with h ≤ b < h+L.
The fold records how far the verified consecutive intervals reach. -/
theorem mark_cover {α : Type} (lo hi : α → ℕ) (n : ℕ) (P : Prop)
    (rows : List α) (safe : ∀ x ∈ rows, lo x ≤ n → n ≤ hi x → P) (start : ℕ) :
    n ≤ rows.foldl (fun t x => if lo x ≤ t+1 then max t (hi x) else t) start → n ≤ start ∨ P := by
  induction rows generalizing start with
  | nil => exact fun h => Or.inl h
  | cons x xs ih =>
    intro h
    have next := ih (fun _ hx => safe _ (List.mem_cons_of_mem _ hx))
      (if lo x ≤ start+1 then max start (hi x) else start) h
    rcases next with H|result
    · by_cases low : lo x ≤ start+1
      · rw [if_pos low] at H
        by_cases old : n ≤ start
        · exact Or.inl old
        · exact Or.inr (safe x (List.mem_cons_self ..) (by omega) (by omega))
      · exact Or.inl (by simpa [low] using H)
    · exact Or.inr result

theorem net_of_marks (m s r L : ℕ) (marks : List ℕ)
    (hit : ∀ b ∈ marks, (s*b)*(22*(s*b)-9) % m = r%m)
    (all : m ≤ marks.foldl (fun t b => if b+2-L ≤ t+1 then max t (b+1) else t) 0)
    (h : ℕ) (hh : h < m) :
    ∃ j<L, (s*(h+j))*(22*(s*(h+j))-9) ≡ r [MOD m] := by
  let P := ∃ j<L, (s*(h+j))*(22*(s*(h+j))-9) ≡ r [MOD m]
  have safe (b : ℕ) (mem : b ∈ marks) (small : b+2-L ≤ h+1) (big : h+1 ≤ b+1) : P := by
    exact ⟨b-h,by omega,by rw [show h+(b-h)=b by omega]; exact hit b mem⟩
  exact (mark_cover (fun b => b+2-L) (fun b => b+1) (h+1) P marks safe 0
    ((Nat.succ_le_of_lt hh).trans all)).resolve_left (by omega)

/-- A finite list of multipliers certifies a practical product at every
starting value v at least as large as the checked practical base. -/
theorem practical_factors (fs : List ℕ) (v B : ℕ) (init : IsPractical v) (large : B≤v)
    (checked : (fs.foldr (fun p (rest : ℕ → Bool) u =>
      decide (0<p ∧ p≤u+1) && rest (u*p)) (fun _ => true)) B = true) :
    IsPractical (v*fs.prod) := by
  induction fs generalizing v B with
  | nil => simpa using init
  | cons p ps ih =>
    simp only [List.foldr_cons,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨hp,le⟩,tail⟩ := checked
    have self := Finset.single_le_sum (f:=fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self _ init.1.ne')
    have ext := practical_mul init hp (by omega : p≤(∑ d ∈ v.divisors,d)+1)
    simpa only [List.prod_cons,Nat.mul_assoc] using
      ih (v*p) (B*p) ext (Nat.mul_le_mul_right _ large) tail

theorem core_sigma (a b m : ℕ) (c2 : m.Coprime 2) (c11 : m.Coprime 11) :
    (∑ d ∈ (m*(2^a*11^b)).divisors,d)=
      (∑ d ∈ m.divisors,d)*(∑ i ∈ Finset.range (a+1),2^i)*(∑ i ∈ Finset.range (b+1),11^i) := by
  rw [Nat.Coprime.sum_divisors_mul ((c2.pow_right a).mul_right (c11.pow_right b)),
    Nat.Coprime.sum_divisors_mul (Nat.Coprime.pow a b (by decide : Nat.Coprime 2 11)),
    Nat.sum_divisors_prime_pow Nat.prime_two,Nat.sum_divisors_prime_pow (by decide : Nat.Prime 11)]
  ring

/-- A root net for a finite seed can be reused on every scale 4096^h
when the modulus divides 4095. -/
theorem scale_window (a b m s W r L h n : ℕ) (marks fs : List ℕ)
    (mp : 0 < m) (c2 : m.Coprime 2) (c11 : m.Coprime 11)
    (period : m ∣ 4095) (shape : 2^a*11^b=s) (factors : fs.prod=m*11^b)
    (small : (fs.foldr (fun p (rest : ℕ → Bool) u =>
      decide (0<p ∧ p≤u+1) && rest (u*p)) (fun _ => true)) (2^a) = true) (weight : (∑ d ∈ (m*s).divisors,d)=W)
    (cl : n ≡ r [MOD m])
    (hit : ∀ j ∈ marks, (s*j)*(22*(s*j)-9)%m=r%m)
    (net : m ≤ marks.foldl (fun t j => if j+2-L ≤ t+1 then max t (j+1) else t) 0)
    (low : 22*(L*s)^2*16777216^h ≤ n) (high : n ≤ m*s*W*16777216^h) : n ∉ S := by
  let z := 4096^h
  have zp : 0<z := by dsimp [z]; positivity
  let : NeZero m := ⟨mp.ne'⟩
  have unit : (z:ZMod m)=1 := by
    have shift : (4095:ZMod m)=0 := (ZMod.natCast_eq_zero_iff ..).mpr period
    have one : ((4096:ℕ):ZMod m)=1 := by
      rw [show (4096:ℕ)=4095+1 by decide,Nat.cast_add,Nat.cast_one]
      change (4095:ZMod m)+1=1
      rw [shift,zero_add]
    dsimp [z]; rw [Nat.cast_pow,one,one_pow]
  have zz : z^2=16777216^h := by dsimp [z]; rw [←pow_mul,Nat.mul_comm h 2,pow_mul]; rfl
  let t := 2^(a+12*h)*11^b
  have tp : 0<t := by dsimp [t]; positivity
  have factor : t=z*s := by dsimp [t,z]; rw [pow_add,pow_mul,←shape]; ring
  have cop : m.Coprime t := (c2.pow_right _).mul_right (c11.pow_right _)
  obtain ⟨i,hi⟩ := root_binary 22 9 (by decide) (by decide) (by decide) (a+12*h) n
  obtain ⟨v,hv⟩ := root_eleven b n
  obtain ⟨u,ul,ur⟩ := lift_congruence _ (polynomial_compatible 22 9 (by decide))
    (2^(a+12*h)) (11^b) i v n (by positivity) (by positivity) (Nat.Coprime.pow _ _ (by decide)) hi hv
  change u<t at ul
  let inv := ZMod.unitOfCoprime t cop.symm
  let d := (↑inv⁻¹*(u:ZMod m) : ZMod m).val
  have recover : (t:ZMod m)*(d:ZMod m)=u := by
    dsimp only [d]; rw [ZMod.natCast_zmod_val]
    change (inv:ZMod m)*(↑inv⁻¹*(u:ZMod m))=u
    rw [←mul_assoc,Units.mul_inv,one_mul]
  obtain ⟨j,jl,jroot⟩ := net_of_marks m s r L marks hit net d (ZMod.val_lt _)
  let x := u+j*t
  have short : x<L*t := by
    have le := Nat.mul_le_mul_right t (Nat.succ_le_of_lt jl)
    rw [Nat.succ_mul] at le; dsimp [x]; omega
  have lv : 22*(L*t)^2 ≤ n := by rw [factor]; rw [←zz] at low; convert low using 1; ring
  have sq := Nat.pow_lt_pow_left short (by decide : 2≠0)
  have below : x*(22*x-9)<n := by
    have w := Nat.mul_le_mul_left x (Nat.sub_le (22*x) 9)
    nlinarith only [sq,lv,w]
  have root : x*(22*x-9) ≡ n [MOD m*t] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    constructor
    · apply Nat.ModEq.trans _ (jroot.trans cl.symm)
      apply polynomial_compatible 22 9 (by decide)
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      have sc : (s:ZMod m)=(t:ZMod m) := by rw [factor,Nat.cast_mul,unit,one_mul]
      dsimp [x]; push_cast; rw [sc,mul_add,recover]; ring
    · apply Nat.ModEq.trans _ ur
      apply polynomial_compatible 22 9 (by decide)
      exact (Nat.add_mul_mod_self_right u j t : _)
  obtain ⟨y,eq⟩ := (Nat.modEq_iff_dvd' below.le).mp root
  have E : m*t*y+x*(22*x-9)=n := by omega
  have yp : 0<y := by
    cases y with
    | zero => exact (below.ne (by simpa using E)).elim
    | succ y => exact Nat.succ_pos _
  have seed := practical_factors fs (2^(a+12*h)) (2^a) (practical_two_pow _) (Nat.pow_le_pow_right (by decide : 0<2) (by omega)) small
  have pr : IsPractical (m*t) := by
    rw [factors] at seed
    convert seed using 1; dsimp [t]; ring
  have spos : 0<s := by rw [←shape]; positivity
  have H := sigma_mul_lower z (m*s) zp (by positivity)
  rw [weight,show z*(m*s)=m*t by rw [factor]; ring] at H
  have cover : n ≤ (m*t)*(∑ d ∈ (m*t).divisors,d) := by
    calc
      n ≤ m*s*W*16777216^h := high
      _ = m*t*(z*W) := by rw [factor,←zz]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ H
  have yle := Nat.le_of_mul_le_mul_left (le_trans (by omega : m*t*y≤n) cover) (Nat.mul_pos mp tp)
  exact fun e => e.2 ⟨m*t*y,2*x,practical_mul pr yp (by omega),by rw [thirteen_even]; exact E.symm⟩

end PracticalQuadratic

namespace PracticalQuadratic
open OMA.S_oeis_a373616

/-- One finite interval between two consecutive powers of 4096² determines
all larger intervals after scaling. Each table gives an ordered cover of
that interval for one residue class. -/
theorem catalog (P r n : ℕ) (period : P ∣ 4095) (residue : n%P=r) (start : 1612172<n)
    (rows : List ((ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ)) :
    let valid := fun row : (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ =>
      let ⟨⟨lo,hi⟩,a,b,m,L,fs,marks⟩ := row
      let s := 2^a*11^b
      let W := (∑ i ∈ m.divisors,i)*(∑ i ∈ Finset.range (a+1),2^i)*(∑ i ∈ Finset.range (b+1),11^i)
      decide (0 < m ∧ m.Coprime 2 ∧ m.Coprime 11 ∧ m ∣ P ∧ fs.prod=m*11^b ∧
        (fs.foldr (fun p (rest : ℕ → Bool) u => decide (0<p ∧ p≤u+1) && rest (u*p)) (fun _ => true)) (2^a)=true ∧
        marks.all (fun j => decide ((s*j)*(22*(s*j)-9)%m=r%m)) = true ∧
        m ≤ marks.foldl (fun t j => if j+2-L ≤ t+1 then max t (j+1) else t) 0 ∧
        22*(L*s)^2 ≤ lo ∧ hi+1 ≤ m*s*W)
    rows.all valid = true →
    1612173*16777216-1 ≤ rows.foldl (fun t row => if row.1.1 ≤ t+1 then max t row.1.2 else t) 1612172 →
    n ∉ S := by
  dsimp only
  intro ok reached
  let h := Nat.log 16777216 (n/1612173)
  let scale := 16777216^h
  have positive : 0<scale := by dsimp [scale]; positivity
  have divpos : 0<n/1612173 := Nat.div_pos (by omega) (by decide)
  have low := (Nat.le_div_iff_mul_le (by decide : 0<1612173)).mp (Nat.pow_log_le_self 16777216 divpos.ne')
  have high := (Nat.div_lt_iff_lt_mul (by decide : 0<1612173)).mp
    (Nat.lt_pow_succ_log_self (by decide : 1<16777216) (n/1612173))
  change scale*1612173 ≤ n at low
  change n < 16777216^(h+1)*1612173 at high
  rw [pow_succ] at high
  let v := n/scale
  have vl : 1612173 ≤ v := (Nat.le_div_iff_mul_le positive).mpr (by simpa [Nat.mul_comm] using low)
  have vu : v < 1612173*16777216 := (Nat.div_lt_iff_lt_mul positive).mpr (by
    simpa only [scale,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using high)
  apply (mark_cover (fun row => row.1.1) (fun row => row.1.2) v (n ∉ S) rows ?_ 1612172
    ((show v ≤ 1612173*16777216-1 by omega).trans reached)).resolve_left (by omega)
  rintro ⟨⟨lo,hi⟩,a,b,m,L,fs,marks⟩ mem loBound hiBound
  have data := List.all_eq_true.mp ok _ mem
  simp only [decide_eq_true_eq] at data
  obtain ⟨mp,c2,c11,divides,prod,accepted,good,net,lower,upper⟩ := data
  let s := 2^a*11^b
  let W := (∑ i ∈ m.divisors,i)*(∑ i ∈ Finset.range (a+1),2^i)*(∑ i ∈ Finset.range (b+1),11^i)
  have cl : n ≡ r [MOD P] := by rw [←residue]; exact (Nat.mod_modEq ..).symm
  apply scale_window a b m s W r L h n marks fs mp c2 c11 (divides.trans period) rfl prod accepted
    (core_sigma a b m c2 c11) (cl.of_dvd divides)
    (fun j hj => of_decide_eq_true (List.all_eq_true.mp good j hj)) net
  · exact (Nat.le_div_iff_mul_le positive).mp (lower.trans loBound)
  · have less := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_of_le hiBound)
    exact less.le.trans (Nat.mul_le_mul_right scale upper)

end PracticalQuadratic

namespace PracticalQuadratic
open OMA.S_oeis_a373616

private theorem band_63_36 (n : ℕ) (hr : n%63=36) (large : 1612172<n) : n ∉ S := by
  apply catalog 63 36 n (by decide) hr large [
    ((1612173,1853279),3,1,9,3,[3, 3, 11],[0, 3, 6, 9]),
    ((1824768,3249791),4,0,63,18,[3, 3, 7],[6, 9, 27, 30, 48, 51, 69]),
    ((3244032,13208831),5,0,63,12,[3, 3, 7],[3, 15, 24, 36, 45, 57, 66]),
    ((12976128,15305471),8,0,9,3,[3, 3],[0, 3, 6, 9]),
    ((13799808,24216191),2,1,63,18,[3, 3, 7, 11],[6, 9, 27, 30, 48, 51, 69]),
    ((20275200,53254655),6,0,63,15,[3, 3, 7],[12, 18, 33, 39, 54, 60, 75]),
    ((24532992,103783679),3,1,63,12,[3, 3, 7, 11],[3, 15, 24, 36, 45, 57, 66]),
    ((98131968,125528831),6,1,9,3,[3, 3, 11],[0, 3, 6, 9]),
    ((116785152,213857279),7,0,63,18,[3, 3, 7],[6, 9, 27, 30, 48, 51, 69]),
    ((207618048,857106431),8,0,63,12,[3, 3, 7],[3, 15, 24, 36, 45, 57, 66]),
    ((830472192,981227519),11,0,9,3,[3, 3],[0, 3, 6, 9]),
    ((883187712,1743565823),5,1,63,18,[3, 3, 7, 11],[6, 9, 27, 30, 48, 51, 69]),
    ((1570111488,7029614591),6,1,63,12,[3, 3, 7, 11],[3, 15, 24, 36, 45, 57, 66]),
    ((6679107072,12652960319),3,2,63,18,[3, 3, 7, 11, 11],[6, 9, 27, 30, 48, 51, 69]),
    ((11873968128,52298902655),4,2,63,12,[3, 3, 7, 11, 11],[3, 15, 24, 36, 45, 57, 66]),
    ((50510747232,76602734207),1,3,63,18,[3, 3, 7, 11, 11, 11],[6, 9, 27, 30, 48, 51, 69]),
    ((74212300800,212569733375),5,2,63,15,[3, 3, 7, 11, 11],[12, 18, 33, 39, 54, 60, 75]),
    ((100487135232,452995006463),9,1,63,12,[3, 3, 7, 11],[3, 15, 24, 36, 45, 57, 66]),
    ((427462852608,857027179007),6,2,63,18,[3, 3, 7, 11, 11],[6, 9, 27, 30, 48, 51, 69]),
    ((850403524608,3517470867455),14,0,63,12,[3, 3, 7],[3, 15, 24, 36, 45, 57, 66]),
    ((3232687822848,6332492694527),4,3,63,18,[3, 3, 7, 11, 11, 11],[6, 9, 27, 30, 48, 51, 69]),
    ((5747000573952,25738518693887),5,3,63,12,[3, 3, 7, 11, 11, 11],[3, 15, 24, 36, 45, 57, 66]),
    ((24447201660288,27047774650367),2,4,63,18,[3, 3, 7, 11, 11, 11, 11],[6, 9, 27, 30, 48, 51, 69])]
  · decide +kernel
  · decide +kernel

theorem class_63 (n : ℕ) (large : 1612172<n) (mem : n%63 ∈ [36]) : n ∉ S := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  exact band_63_36 n mem large

private theorem band_105_31 (n : ℕ) (hr : n%105=31) (large : 1612172<n) : n ∉ S := by
  apply catalog 105 31 n (by decide) hr large [
    ((1612173,2419199),3,0,105,32,[3, 5, 7],[13, 31, 38, 41, 73, 76, 83, 101, 118]),
    ((2252800,2926079),6,0,15,5,[3, 5],[1, 2, 7, 11, 16]),
    ((2483712,9999359),4,0,105,21,[3, 5, 7],[19, 38, 59, 68, 73, 89, 94, 103, 124]),
    ((9011200,40642559),5,0,105,20,[3, 5, 7],[19, 34, 47, 62, 82, 89, 97, 104, 124]),
    ((39739392,163860479),6,0,105,21,[3, 5, 7],[17, 31, 41, 52, 62, 76, 97, 101, 122]),
    ((68147200,319334399),3,1,105,20,[3, 5, 7, 11],[13, 26, 41, 61, 68, 76, 83, 103, 118]),
    ((300529152,1319915519),4,1,105,21,[3, 5, 7, 11],[13, 34, 38, 59, 73, 83, 94, 104, 118]),
    ((515363200,1946609279),1,2,105,20,[3, 5, 7, 11, 11],[19, 34, 47, 62, 82, 89, 97, 104, 124]),
    ((1666711552,2637250559),8,0,105,34,[3, 5, 7],[13, 19, 34, 68, 83, 89, 103, 104, 118]),
    ((2272751712,9084176639),2,2,105,21,[3, 5, 7, 11, 11],[17, 31, 41, 52, 62, 76, 97, 101, 122]),
    ((8548384768,11603902463),8,1,21,7,[3, 7, 11],[5, 10, 17, 19, 26]),
    ((10173284352,42257940479),10,0,105,21,[3, 5, 7],[17, 26, 31, 47, 52, 61, 82, 101, 122]),
    ((36909875200,169073049599),11,0,105,20,[3, 5, 7],[13, 26, 41, 61, 68, 76, 83, 103, 118]),
    ((162772549632,676374773759),12,0,105,21,[3, 5, 7],[13, 34, 38, 59, 73, 83, 94, 104, 118]),
    ((581824438272,2637006704639),6,2,105,21,[3, 5, 7, 11, 11],[17, 26, 31, 47, 52, 61, 82, 101, 122]),
    ((2110927667200,10589554483199),7,2,105,20,[3, 5, 7, 11, 11],[13, 26, 41, 61, 68, 76, 83, 103, 118]),
    ((9309191012352,27047774650367),8,2,105,21,[3, 5, 7, 11, 11],[13, 34, 38, 59, 73, 83, 94, 104, 118])]
  · decide +kernel
  · decide +kernel

theorem class_105 (n : ℕ) (large : 1612172<n) (mem : n%105 ∈ [31]) : n ∉ S := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  exact band_105_31 n mem large

private theorem band_315_0 (n : ℕ) (hr : n%315=0) (large : 1612172<n) : n ∉ S := by
  apply catalog 315 0 n (by decide) hr large [
    ((1612173,5503679),2,0,315,42,[3, 3, 5, 7],[0, 18, 60, 63, 105, 123, 165, 168, 210, 228, 270, 273, 315]),
    ((4105728,23587199),3,0,315,54,[3, 3, 5, 7],[0, 9, 30, 84, 105, 114, 135, 189, 210, 219, 240, 294, 315]),
    ((12976128,97493759),4,0,315,48,[3, 3, 5, 7],[0, 15, 42, 57, 105, 120, 147, 162, 210, 225, 252, 267, 315]),
    ((34265088,396264959),5,0,315,39,[3, 3, 5, 7],[0, 21, 60, 81, 105, 126, 165, 186, 210, 231, 270, 291, 315]),
    ((259129728,3113510399),3,1,315,39,[3, 3, 5, 7, 11],[0, 39, 60, 84, 105, 144, 165, 189, 210, 249, 270, 294, 315]),
    ((2543321088,25713192959),8,0,315,42,[3, 3, 5, 7],[0, 42, 60, 102, 105, 147, 165, 207, 210, 252, 270, 312, 315]),
    ((19233865728,210888437759),6,1,315,42,[3, 3, 5, 7, 11],[0, 18, 60, 63, 105, 123, 165, 168, 210, 228, 270, 273, 315]),
    ((140349800448,1648462233599),11,0,315,39,[3, 3, 5, 7],[0, 39, 60, 84, 105, 144, 165, 189, 210, 249, 270, 294, 315]),
    ((1061395365888,13589850193919),9,1,315,39,[3, 3, 5, 7, 11],[0, 21, 60, 81, 105, 126, 165, 186, 210, 231, 270, 291, 315]),
    ((10417443176448,27047774650367),14,0,315,42,[3, 3, 5, 7],[0, 18, 60, 63, 105, 123, 165, 168, 210, 228, 270, 273, 315])]
  · decide +kernel
  · decide +kernel

private theorem band_315_1 (n : ℕ) (hr : n%315=1) (large : 1612172<n) : n ∉ S := by
  apply catalog 315 1 n (by decide) hr large [
    ((1612173,5503679),2,0,315,61,[3, 3, 5, 7],[1, 17, 71, 127, 136, 197, 206, 262, 316]),
    ((4259200,15966719),1,1,105,20,[3, 5, 7, 11],[4, 19, 32, 47, 67, 74, 82, 89, 109]),
    ((13799808,24216191),2,1,63,18,[3, 3, 7, 11],[13, 23, 41, 58, 76]),
    ((18783072,74511359),2,1,105,21,[3, 5, 7, 11],[2, 16, 37, 41, 62, 76, 86, 97, 107]),
    ((36951552,97493759),4,0,315,81,[3, 3, 5, 7],[34, 79, 83, 128, 209, 223, 254, 268, 349]),
    ((89413632,396264959),5,0,315,63,[3, 3, 5, 7],[17, 64, 127, 134, 197, 199, 262, 269, 332]),
    ((369098752,1597639679),6,0,315,64,[3, 3, 5, 7],[32, 67, 131, 166, 221, 256, 257, 292, 347]),
    ((883187712,3113510399),3,1,315,72,[3, 3, 5, 7, 11],[38, 43, 101, 106, 178, 218, 241, 281, 353]),
    ((2306867200,10559324159),9,0,105,20,[3, 5, 7],[4, 19, 32, 47, 67, 74, 82, 89, 109]),
    ((10173284352,42257940479),10,0,105,21,[3, 5, 7],[2, 16, 37, 41, 62, 76, 86, 97, 107]),
    ((36364027392,160919700479),4,2,105,21,[3, 5, 7, 11, 11],[8, 29, 38, 43, 59, 64, 73, 94, 113]),
    ((131932979200,654060718079),5,2,105,20,[3, 5, 7, 11, 11],[4, 19, 32, 47, 67, 74, 82, 89, 109]),
    ((581824438272,2637006704639),6,2,105,21,[3, 5, 7, 11, 11],[2, 16, 37, 41, 62, 76, 86, 97, 107]),
    ((2604360794112,10822987284479),14,0,105,21,[3, 5, 7],[1, 17, 22, 31, 52, 71, 92, 101, 106]),
    ((9448928051200,27047774650367),15,0,105,20,[3, 5, 7],[11, 26, 46, 53, 61, 68, 88, 103, 116])]
  · decide +kernel
  · decide +kernel

private theorem band_315_45 (n : ℕ) (hr : n%315=45) (large : 1612172<n) : n ∉ S := by
  apply catalog 315 45 n (by decide) hr large [
    ((1612173,5503679),2,0,315,48,[3, 3, 5, 7],[33, 48, 75, 90, 138, 153, 180, 195, 243, 258, 285, 300, 348]),
    ((2141568,23587199),3,0,315,39,[3, 3, 5, 7],[24, 45, 69, 90, 129, 150, 174, 195, 234, 255, 279, 300, 339]),
    ((16195608,155675519),1,1,315,39,[3, 3, 5, 7, 11],[6, 45, 66, 90, 111, 150, 171, 195, 216, 255, 276, 300, 321]),
    ((46382688,726485759),2,1,315,33,[3, 3, 5, 7, 11],[3, 33, 45, 75, 108, 138, 150, 180, 213, 243, 255, 285, 318]),
    ((467140608,1838453759),9,0,45,9,[3, 3, 5],[0, 6, 15, 21, 30, 36, 45]),
    ((1202116608,12869176319),4,1,315,42,[3, 3, 5, 7, 11],[27, 45, 87, 90, 132, 150, 192, 195, 237, 255, 297, 300, 342]),
    ((8771862528,102953410559),9,0,315,39,[3, 3, 5, 7],[6, 45, 66, 90, 111, 150, 171, 195, 216, 255, 276, 300, 321]),
    ((66337210368,846874828799),7,1,315,39,[3, 3, 5, 7, 11],[24, 45, 69, 90, 129, 150, 174, 195, 234, 255, 279, 300, 339]),
    ((651090198528,6594654044159),12,0,315,42,[3, 3, 5, 7],[27, 45, 87, 90, 132, 150, 192, 195, 237, 255, 297, 300, 342]),
    ((4923869626368,27047774650367),10,1,315,42,[3, 3, 5, 7, 11],[3, 45, 48, 90, 108, 150, 153, 195, 213, 255, 258, 300, 318])]
  · decide +kernel
  · decide +kernel

private theorem band_315_63 (n : ℕ) (hr : n%315=63) (large : 1612172<n) : n ∉ S := by
  apply catalog 315 63 n (by decide) hr large [
    ((1612173,5503679),2,0,315,60,[3, 3, 5, 7],[39, 84, 144, 189, 249, 294, 354]),
    ((5068800,7076159),5,0,45,15,[3, 3, 5],[3, 18, 33, 48]),
    ((6133248,7660223),4,1,9,3,[3, 3, 11],[0, 3, 6, 9]),
    ((7299072,13208831),5,0,63,18,[3, 3, 7],[0, 18, 21, 39, 42, 60, 63]),
    ((12976128,53254655),6,0,63,12,[3, 3, 7],[0, 9, 21, 30, 42, 51, 63]),
    ((45619200,97493759),4,0,315,90,[3, 3, 5, 7],[21, 36, 126, 141, 231, 246, 336]),
    ((81100800,396264959),5,0,315,60,[3, 3, 5, 7],[18, 63, 123, 168, 228, 273, 333]),
    ((344995200,726485759),2,1,315,90,[3, 3, 5, 7, 11],[84, 99, 189, 204, 294, 309, 399]),
    ((613324800,3113510399),3,1,315,60,[3, 3, 5, 7, 11],[42, 102, 147, 207, 252, 312, 357]),
    ((2919628800,6415718399),7,0,315,90,[3, 3, 5, 7],[42, 57, 147, 162, 252, 267, 357]),
    ((6280445952,28229160959),7,1,63,12,[3, 3, 7, 11],[0, 9, 21, 30, 42, 51, 63]),
    ((22079692800,52306974719),5,1,315,90,[3, 3, 5, 7, 11],[63, 78, 168, 183, 273, 288, 378]),
    ((47495872512,212569733375),5,2,63,12,[3, 3, 7, 11, 11],[0, 9, 21, 30, 42, 51, 63]),
    ((186856243200,412014919679),10,0,315,90,[3, 3, 5, 7],[84, 99, 189, 204, 294, 309, 399]),
    ((401948540928,1812865646591),10,1,63,12,[3, 3, 7, 11],[0, 9, 21, 30, 42, 51, 63]),
    ((1709851410432,3441605207039),7,2,63,18,[3, 3, 7, 11, 11],[0, 18, 21, 39, 42, 60, 63]),
    ((3401614098432,14070098165759),15,0,63,12,[3, 3, 7],[0, 9, 21, 30, 42, 51, 63]),
    ((14030763120000,27047774650367),3,3,315,75,[3, 3, 5, 7, 11, 11, 11],[42, 72, 147, 177, 252, 282, 357])]
  · decide +kernel
  · decide +kernel

private theorem band_315_70 (n : ℕ) (hr : n%315=70) (large : 1612172<n) : n ∉ S := by
  apply catalog 315 70 n (by decide) hr large [
    ((1612173,2419199),3,0,105,21,[3, 5, 7],[14, 35, 44, 49, 65, 70, 79, 100, 119]),
    ((2252800,9999359),4,0,105,20,[3, 5, 7],[7, 22, 35, 50, 70, 77, 85, 92, 112]),
    ((9934848,40642559),5,0,105,21,[3, 5, 7],[11, 25, 35, 46, 56, 70, 91, 95, 116]),
    ((17036800,74511359),2,1,105,20,[3, 5, 7, 11],[8, 28, 35, 43, 50, 70, 85, 98, 113]),
    ((70647808,163860479),6,0,105,28,[3, 5, 7],[23, 28, 35, 58, 65, 70, 98, 100, 128]),
    ((75132288,319334399),3,1,105,21,[3, 5, 7, 11],[4, 14, 25, 35, 49, 70, 74, 95, 109]),
    ((169047648,726485759),2,1,315,63,[3, 3, 5, 7, 11],[43, 70, 133, 155, 218, 245, 295, 308, 358]),
    ((568187928,1946609279),1,2,105,21,[3, 5, 7, 11, 11],[11, 25, 35, 46, 56, 70, 91, 95, 116]),
    ((1766195200,6415718399),7,0,315,70,[3, 3, 5, 7],[35, 64, 134, 154, 190, 224, 260, 280, 350]),
    ((4582217728,12869176319),4,1,315,82,[3, 3, 5, 7, 11],[77, 112, 140, 175, 212, 247, 275, 310, 392]),
    ((9227468800,42257940479),10,0,105,20,[3, 5, 7],[8, 28, 35, 43, 50, 70, 85, 98, 113]),
    ((40693137408,169073049599),11,0,105,21,[3, 5, 7],[4, 14, 25, 35, 49, 70, 74, 95, 109]),
    ((145456109568,654060718079),5,2,105,21,[3, 5, 7, 11, 11],[16, 35, 56, 65, 70, 86, 91, 100, 121]),
    ((527731916800,2637006704639),6,2,105,20,[3, 5, 7, 11, 11],[8, 28, 35, 43, 50, 70, 85, 98, 113]),
    ((2327297753088,10589554483199),7,2,105,21,[3, 5, 7, 11, 11],[4, 14, 25, 35, 49, 70, 74, 95, 109]),
    ((10417443176448,27047774650367),15,0,105,21,[3, 5, 7],[14, 35, 44, 49, 65, 70, 79, 100, 119])]
  · decide +kernel
  · decide +kernel

private theorem band_315_90 (n : ℕ) (hr : n%315=90) (large : 1612172<n) : n ∉ S := by
  apply catalog 315 90 n (by decide) hr large [
    ((1612173,5503679),2,0,315,63,[3, 3, 5, 7],[30, 93, 135, 198, 240, 303, 345]),
    ((1824768,7076159),5,0,45,9,[3, 3, 5],[0, 6, 15, 21, 30, 36, 45]),
    ((6133248,12972959),2,1,45,12,[3, 3, 5, 11],[0, 3, 15, 18, 30, 33, 45]),
    ((9934848,23587199),3,0,315,84,[3, 3, 5, 7],[15, 99, 120, 204, 225, 309, 330]),
    ((22353408,97493759),4,0,315,63,[3, 3, 5, 7],[60, 102, 165, 207, 270, 312, 375]),
    ((75132288,155675519),1,1,315,84,[3, 3, 5, 7, 11],[15, 36, 120, 141, 225, 246, 330]),
    ((104361048,338918579),1,2,45,9,[3, 3, 5, 11, 11],[0, 6, 15, 21, 30, 36, 45]),
    ((220796928,934053119),5,1,45,9,[3, 3, 5, 11],[0, 6, 15, 21, 30, 36, 45]),
    ((467140608,1838453759),9,0,45,9,[3, 3, 5],[0, 6, 15, 21, 30, 36, 45]),
    ((1669776768,6778371599),3,2,45,9,[3, 3, 5, 11, 11],[0, 9, 15, 24, 30, 39, 45]),
    ((5722472448,25713192959),8,0,315,63,[3, 3, 5, 7],[30, 72, 135, 177, 240, 282, 345]),
    ((20454765408,88570722239),2,2,315,63,[3, 3, 5, 7, 11, 11],[15, 78, 120, 183, 225, 288, 330]),
    ((56524013568,242675896319),9,1,45,9,[3, 3, 5, 11],[0, 6, 15, 21, 30, 36, 45]),
    ((202042988928,820743580799),3,3,45,9,[3, 3, 5, 11, 11, 11],[0, 9, 15, 24, 30, 39, 45]),
    ((692419166208,3394141470719),8,1,315,63,[3, 3, 5, 7, 11],[60, 102, 165, 207, 270, 312, 375]),
    ((3232687822848,13788492157439),5,3,45,9,[3, 3, 5, 11, 11, 11],[0, 6, 15, 21, 30, 36, 45]),
    ((11078706659328,27047774650367),10,1,315,63,[3, 3, 5, 7, 11],[15, 78, 120, 183, 225, 288, 330])]
  · decide +kernel
  · decide +kernel

private theorem band_315_108 (n : ℕ) (hr : n%315=108) (large : 1612172<n) : n ∉ S := by
  apply catalog 315 108 n (by decide) hr large [
    ((1612173,3249791),4,0,63,12,[3, 3, 7],[3, 12, 24, 33, 45, 54, 66]),
    ((2851200,5503679),2,0,315,90,[3, 3, 5, 7],[54, 69, 159, 174, 264, 279, 369]),
    ((5068800,23587199),3,0,315,60,[3, 3, 5, 7],[27, 87, 132, 192, 237, 297, 342]),
    ((20275200,28529279),6,0,45,15,[3, 3, 5],[9, 24, 39, 54]),
    ((24532992,31135103),5,1,9,3,[3, 3, 11],[0, 3, 6, 9]),
    ((29196288,53254655),6,0,63,18,[3, 3, 7],[3, 6, 24, 27, 45, 48, 66]),
    ((51904512,213857279),7,0,63,12,[3, 3, 7],[3, 12, 24, 33, 45, 54, 66]),
    ((182476800,396264959),5,0,315,90,[3, 3, 5, 7],[33, 48, 138, 153, 243, 258, 348]),
    ((392527872,1743565823),5,1,63,12,[3, 3, 7, 11],[3, 12, 24, 33, 45, 54, 66]),
    ((1379980800,3113510399),3,1,315,90,[3, 3, 5, 7, 11],[12, 27, 117, 132, 222, 237, 327]),
    ((2453299200,12869176319),4,1,315,60,[3, 3, 5, 7, 11],[6, 66, 111, 171, 216, 276, 321]),
    ((11678515200,25713192959),8,0,315,90,[3, 3, 5, 7],[6, 96, 111, 201, 216, 306, 321]),
    ((25121783808,113138049023),8,1,63,12,[3, 3, 7, 11],[3, 12, 24, 33, 45, 54, 66]),
    ((106865713152,212569733375),5,2,63,18,[3, 3, 7, 11, 11],[3, 6, 24, 27, 45, 48, 66]),
    ((189983490048,857027179007),6,2,63,12,[3, 3, 7, 11, 11],[3, 12, 24, 33, 45, 54, 66]),
    ((747424972800,1648462233599),11,0,315,90,[3, 3, 5, 7],[12, 27, 117, 132, 222, 237, 327]),
    ((1607794163712,7253233827839),11,1,63,12,[3, 3, 7, 11],[3, 12, 24, 33, 45, 54, 66]),
    ((6839405641728,13793413810175),8,2,63,18,[3, 3, 7, 11, 11],[3, 6, 24, 27, 45, 48, 66]),
    ((13606456393728,27047774650367),16,0,63,12,[3, 3, 7],[3, 12, 24, 33, 45, 54, 66])]
  · decide +kernel
  · decide +kernel

private theorem band_315_126 (n : ℕ) (hr : n%315=126) (large : 1612172<n) : n ∉ S := by
  apply catalog 315 126 n (by decide) hr large [
    ((1612173,23587199),3,0,315,33,[3, 3, 5, 7],[21, 51, 63, 93, 126, 156, 168, 198, 231, 261, 273, 303, 336]),
    ((11595672,155675519),1,1,315,33,[3, 3, 5, 7, 11],[9, 42, 72, 84, 114, 147, 177, 189, 219, 252, 282, 294, 324]),
    ((116785152,459164159),8,0,45,9,[3, 3, 5],[3, 9, 18, 24, 33, 39, 48]),
    ((300529152,3113510399),3,1,315,42,[3, 3, 5, 7, 11],[18, 21, 63, 81, 123, 126, 168, 186, 228, 231, 273, 291, 333]),
    ((2192965632,25713192959),8,0,315,39,[3, 3, 5, 7],[18, 39, 63, 84, 123, 144, 168, 189, 228, 249, 273, 294, 333]),
    ((16584302592,210888437759),6,1,315,39,[3, 3, 5, 7, 11],[21, 42, 81, 102, 126, 147, 186, 207, 231, 252, 291, 312, 336]),
    ((162772549632,1648462233599),11,0,315,42,[3, 3, 5, 7],[18, 21, 63, 81, 123, 126, 168, 186, 228, 231, 273, 291, 333]),
    ((1230967406592,13589850193919),9,1,315,42,[3, 3, 5, 7, 11],[39, 42, 84, 102, 144, 147, 189, 207, 249, 252, 294, 312, 354]),
    ((8982387228672,27047774650367),14,0,315,39,[3, 3, 5, 7],[21, 42, 81, 102, 126, 147, 186, 207, 231, 252, 291, 312, 336])]
  · decide +kernel
  · decide +kernel

private theorem band_315_171 (n : ℕ) (hr : n%315=171) (large : 1612172<n) : n ∉ S := by
  apply catalog 315 171 n (by decide) hr large [
    ((1612173,3249791),4,0,63,12,[3, 3, 7],[3, 12, 24, 33, 45, 54, 66]),
    ((2483712,23587199),3,0,315,42,[3, 3, 5, 7],[3, 6, 48, 66, 108, 111, 153, 171, 213, 216, 258, 276, 318]),
    ((18783072,155675519),1,1,315,42,[3, 3, 5, 7, 11],[24, 27, 69, 87, 129, 132, 174, 192, 234, 237, 279, 297, 339]),
    ((137060352,1597639679),6,0,315,39,[3, 3, 5, 7],[6, 27, 66, 87, 111, 132, 171, 192, 216, 237, 276, 297, 321]),
    ((1036518912,12869176319),4,1,315,39,[3, 3, 5, 7, 11],[3, 24, 48, 69, 108, 129, 153, 174, 213, 234, 258, 279, 318]),
    ((10173284352,102953410559),9,0,315,42,[3, 3, 5, 7],[24, 27, 69, 87, 129, 132, 174, 192, 234, 237, 279, 297, 339]),
    ((76935462912,846874828799),7,1,315,42,[3, 3, 5, 7, 11],[3, 6, 48, 66, 108, 111, 153, 171, 213, 216, 258, 276, 318]),
    ((561399201792,6594654044159),12,0,315,39,[3, 3, 5, 7],[3, 24, 48, 69, 108, 129, 153, 174, 213, 234, 258, 279, 318]),
    ((4245581463552,27047774650367),10,1,315,39,[3, 3, 5, 7, 11],[6, 27, 66, 87, 111, 132, 171, 192, 216, 237, 276, 297, 321])]
  · decide +kernel
  · decide +kernel

private theorem band_315_175 (n : ℕ) (hr : n%315=175) (large : 1612172<n) : n ∉ S := by
  apply catalog 315 175 n (by decide) hr large [
    ((1612173,5503679),2,0,315,67,[3, 3, 5, 7],[25, 70, 88, 133, 200, 245, 263, 308, 340]),
    ((5239168,23587199),3,0,315,61,[3, 3, 5, 7],[35, 44, 100, 154, 170, 224, 280, 289, 350]),
    ((17036800,74511359),2,1,105,20,[3, 5, 7, 11],[8, 28, 35, 43, 50, 70, 85, 98, 113]),
    ((70647808,163860479),6,0,105,28,[3, 5, 7],[23, 28, 35, 58, 65, 70, 98, 100, 128]),
    ((147806208,396264959),5,0,315,81,[3, 3, 5, 7],[11, 25, 56, 70, 151, 196, 200, 245, 326]),
    ((357654528,1597639679),6,0,315,63,[3, 3, 5, 7],[28, 35, 98, 100, 163, 170, 233, 280, 343]),
    ((1476395008,6415718399),7,0,315,64,[3, 3, 5, 7],[14, 49, 50, 85, 140, 175, 239, 274, 329]),
    ((3532750848,12869176319),4,1,315,72,[3, 3, 5, 7, 11],[2, 7, 65, 70, 142, 182, 205, 245, 317]),
    ((9227468800,42257940479),10,0,105,20,[3, 5, 7],[8, 28, 35, 43, 50, 70, 85, 98, 113]),
    ((40693137408,169073049599),11,0,105,21,[3, 5, 7],[4, 14, 25, 35, 49, 70, 74, 95, 109]),
    ((145456109568,654060718079),5,2,105,21,[3, 5, 7, 11, 11],[16, 35, 56, 65, 70, 86, 91, 100, 121]),
    ((527731916800,2637006704639),6,2,105,20,[3, 5, 7, 11, 11],[8, 28, 35, 43, 50, 70, 85, 98, 113]),
    ((2327297753088,10589554483199),7,2,105,21,[3, 5, 7, 11, 11],[4, 14, 25, 35, 49, 70, 74, 95, 109]),
    ((9281505701248,27047774650367),3,3,315,61,[3, 3, 5, 7, 11, 11, 11],[35, 44, 100, 154, 170, 224, 280, 289, 350])]
  · decide +kernel
  · decide +kernel

private theorem band_315_211 (n : ℕ) (hr : n%315=211) (large : 1612172<n) : n ∉ S := by
  apply catalog 315 211 n (by decide) hr large [
    ((1612173,2419199),3,0,105,20,[3, 5, 7],[11, 26, 46, 53, 61, 68, 88, 103, 116]),
    ((1824768,3249791),4,0,63,18,[3, 3, 7],[13, 23, 41, 58, 76]),
    ((2483712,9999359),4,0,105,21,[3, 5, 7],[13, 23, 34, 44, 58, 79, 83, 104, 118]),
    ((4259200,15966719),1,1,105,20,[3, 5, 7, 11],[4, 19, 32, 47, 67, 74, 82, 89, 109]),
    ((11917312,23587199),3,0,315,92,[3, 3, 5, 7],[26, 46, 53, 116, 208, 271, 278, 298, 341]),
    ((18783072,74511359),2,1,105,21,[3, 5, 7, 11],[2, 16, 37, 41, 62, 76, 86, 97, 107]),
    ((42261912,155675519),1,1,315,63,[3, 3, 5, 7, 11],[47, 74, 124, 137, 187, 214, 277, 299, 362]),
    ((116785152,396264959),5,0,315,72,[3, 3, 5, 7],[29, 52, 92, 164, 169, 227, 232, 304, 344]),
    ((233233792,726485759),2,1,315,74,[3, 3, 5, 7, 11],[37, 62, 107, 181, 226, 251, 296, 307, 352]),
    ((635830272,2637250559),8,0,105,21,[3, 5, 7],[8, 29, 38, 43, 59, 64, 73, 94, 113]),
    ((2306867200,10559324159),9,0,105,20,[3, 5, 7],[4, 19, 32, 47, 67, 74, 82, 89, 109]),
    ((10173284352,42257940479),10,0,105,21,[3, 5, 7],[2, 16, 37, 41, 62, 76, 86, 97, 107]),
    ((36364027392,160919700479),4,2,105,21,[3, 5, 7, 11, 11],[8, 29, 38, 43, 59, 64, 73, 94, 113]),
    ((131932979200,654060718079),5,2,105,20,[3, 5, 7, 11, 11],[4, 19, 32, 47, 67, 74, 82, 89, 109]),
    ((581824438272,2637006704639),6,2,105,21,[3, 5, 7, 11, 11],[2, 16, 37, 41, 62, 76, 86, 97, 107]),
    ((2604360794112,10822987284479),14,0,105,21,[3, 5, 7],[1, 17, 22, 31, 52, 71, 92, 101, 106]),
    ((9448928051200,27047774650367),15,0,105,20,[3, 5, 7],[11, 26, 46, 53, 61, 68, 88, 103, 116])]
  · decide +kernel
  · decide +kernel

private theorem band_315_216 (n : ℕ) (hr : n%315=216) (large : 1612172<n) : n ∉ S := by
  apply catalog 315 216 n (by decide) hr large [
    ((1612173,2779919),1,1,45,12,[3, 3, 5, 11],[9, 12, 24, 27, 39, 42, 54]),
    ((2483712,5503679),2,0,315,84,[3, 3, 5, 7],[51, 72, 156, 177, 261, 282, 366]),
    ((3449952,12972959),2,1,45,9,[3, 3, 5, 11],[6, 12, 21, 27, 36, 42, 51]),
    ((7299072,28529279),6,0,45,9,[3, 3, 5],[6, 12, 21, 27, 36, 42, 51]),
    ((24532992,55598399),3,1,45,12,[3, 3, 5, 11],[3, 6, 18, 21, 33, 36, 48]),
    ((55199232,229806719),4,1,45,9,[3, 3, 5, 11],[3, 9, 18, 24, 33, 39, 48]),
    ((116785152,459164159),8,0,45,9,[3, 3, 5],[3, 9, 18, 24, 33, 39, 48]),
    ((417444192,1581620039),2,2,45,9,[3, 3, 5, 11, 11],[6, 12, 21, 27, 36, 42, 51]),
    ((1430618112,6415718399),7,0,315,63,[3, 3, 5, 7],[18, 81, 123, 186, 228, 291, 333]),
    ((5113691352,18979440479),1,2,315,63,[3, 3, 5, 7, 11, 11],[9, 72, 114, 177, 219, 282, 324]),
    ((14131003392,60609669119),8,1,45,9,[3, 3, 5, 11],[3, 9, 18, 24, 33, 39, 48]),
    ((50510747232,191506835519),2,3,45,9,[3, 3, 5, 11, 11, 11],[6, 12, 21, 27, 36, 42, 51]),
    ((173104791552,846874828799),7,1,315,63,[3, 3, 5, 7, 11],[36, 78, 141, 183, 246, 288, 351]),
    ((808171955712,3392406800639),4,3,45,9,[3, 3, 5, 11, 11, 11],[3, 9, 18, 24, 33, 39, 48]),
    ((2769676664832,13589850193919),9,1,315,63,[3, 3, 5, 7, 11],[9, 72, 114, 177, 219, 282, 324]),
    ((12930751291392,27047774650367),6,3,45,9,[3, 3, 5, 11, 11, 11],[6, 12, 21, 27, 36, 42, 51])]
  · decide +kernel
  · decide +kernel

theorem class_315 (n : ℕ) (large : 1612172<n) (mem : n%315 ∈ [0, 1, 45, 63, 70, 90, 108, 126, 171, 175, 211, 216]) : n ∉ S := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h
  · exact band_315_0 n h large
  · exact band_315_1 n h large
  · exact band_315_45 n h large
  · exact band_315_63 n h large
  · exact band_315_70 n h large
  · exact band_315_90 n h large
  · exact band_315_108 n h large
  · exact band_315_126 n h large
  · exact band_315_171 n h large
  · exact band_315_175 n h large
  · exact band_315_211 n h large
  · exact band_315_216 n h large

private theorem band_585_0 (n : ℕ) (hr : n%585=0) (large : 1612172<n) : n ∉ S := by
  apply catalog 585 0 n (by decide) hr large [
    ((1612173,3832919),1,0,585,111,[3, 3, 5, 13],[0, 111, 150, 156, 195, 306, 345, 351, 390, 501, 540, 546, 585]),
    ((1980000,17886959),2,0,585,75,[3, 3, 5, 13],[0, 75, 78, 153, 195, 270, 273, 348, 390, 465, 468, 543, 585]),
    ((12976128,76658399),3,0,585,96,[3, 3, 5, 13],[0, 39, 135, 174, 195, 234, 330, 369, 390, 429, 525, 564, 585]),
    ((69861528,505945439),1,1,585,81,[3, 3, 5, 11, 13],[0, 81, 120, 156, 195, 276, 315, 351, 390, 471, 510, 546, 585]),
    ((153331200,2361078719),2,1,585,60,[3, 3, 5, 11, 13],[0, 60, 78, 138, 195, 255, 273, 333, 390, 450, 468, 528, 585]),
    ((1669776768,6778371599),3,2,45,9,[3, 3, 5, 11, 11],[0, 9, 15, 24, 30, 39, 45]),
    ((4441079808,20851084799),7,0,585,111,[3, 3, 5, 13],[0, 39, 45, 84, 195, 234, 240, 279, 390, 429, 435, 474, 585]),
    ((11873968128,169997667839),5,1,585,66,[3, 3, 5, 11, 13],[0, 66, 105, 156, 195, 261, 300, 351, 390, 456, 495, 546, 585]),
    ((56524013568,685387422719),6,1,585,72,[3, 3, 5, 11, 13],[0, 33, 78, 150, 195, 228, 273, 345, 390, 423, 468, 540, 585]),
    ((628044595200,11030959779839),8,1,585,60,[3, 3, 5, 11, 13],[0, 57, 117, 135, 195, 252, 312, 330, 390, 447, 507, 525, 585]),
    ((10865422960128,27047774650367),3,3,585,66,[3, 3, 5, 11, 11, 11, 13],[0, 39, 105, 144, 195, 234, 300, 339, 390, 429, 495, 534, 585])]
  · decide +kernel
  · decide +kernel

private theorem band_585_31 (n : ℕ) (hr : n%585=31) (large : 1612172<n) : n ∉ S := by
  apply catalog 585 31 n (by decide) hr large [
    ((1612173,3832919),1,0,585,117,[3, 3, 5, 13],[14, 32, 149, 157, 274, 292, 409, 482, 599]),
    ((3520000,7862399),3,0,195,50,[3, 5, 13],[8, 23, 73, 86, 88, 101, 151, 166, 203]),
    ((5588352,17886959),2,0,585,126,[3, 3, 5, 13],[7, 16, 137, 146, 241, 367, 371, 497, 592]),
    ((13043800,51891839),1,1,195,35,[3, 5, 11, 13],[19, 32, 49, 62, 97, 127, 149, 179, 214]),
    ((45619200,132088319),5,0,195,45,[3, 5, 13],[2, 22, 67, 74, 119, 139, 152, 184, 197]),
    ((116785152,316854719),4,0,585,144,[3, 3, 5, 13],[4, 148, 238, 239, 329, 473, 499, 563, 589]),
    ((137060352,532546559),6,0,195,39,[3, 5, 13],[1, 11, 37, 76, 92, 131, 157, 167, 196]),
    ((478563712,1037836799),3,1,195,53,[3, 5, 11, 13],[8, 61, 73, 86, 113, 151, 178, 191, 203]),
    ((563279200,2361078719),2,1,585,115,[3, 3, 5, 11, 13],[107, 161, 172, 226, 341, 406, 512, 577, 692]),
    ((1441994752,4289725439),4,1,195,46,[3, 5, 11, 13],[4, 43, 89, 128, 134, 154, 173, 193, 199]),
    ((2372204032,10118908799),3,1,585,118,[3, 3, 5, 11, 13],[86, 113, 203, 256, 346, 373, 463, 581, 671]),
    ((7838674272,29523574079),2,2,195,39,[3, 5, 11, 11, 13],[17, 31, 56, 82, 121, 122, 161, 187, 212]),
    ((22889889792,83567877119),8,0,585,126,[3, 3, 5, 13],[88, 214, 218, 344, 439, 448, 569, 578, 673]),
    ((53427404800,282291609599),7,1,195,35,[3, 5, 11, 13],[16, 46, 68, 98, 133, 146, 163, 176, 211]),
    ((129545101312,685387422719),6,1,585,109,[3, 3, 5, 11, 13],[32, 131, 157, 266, 292, 391, 482, 526, 617]),
    ((597034893312,2752343193599),7,1,585,117,[3, 3, 5, 11, 13],[16, 133, 146, 241, 263, 358, 371, 488, 601]),
    ((2307191603200,11030959779839),8,1,585,115,[3, 3, 5, 11, 13],[8, 73, 179, 244, 359, 413, 424, 478, 593]),
    ((9716547715072,27047774650367),9,1,585,118,[3, 3, 5, 11, 13],[4, 122, 212, 239, 329, 382, 472, 499, 589])]
  · decide +kernel
  · decide +kernel

private theorem band_585_36 (n : ℕ) (hr : n%585=36) (large : 1612172<n) : n ∉ S := by
  apply catalog 585 36 n (by decide) hr large [
    ((1612173,3832919),1,0,585,78,[3, 3, 5, 13],[42, 69, 147, 159, 237, 264, 342, 354, 432, 459, 537, 549, 627]),
    ((3449952,12972959),2,1,45,9,[3, 3, 5, 11],[6, 12, 21, 27, 36, 42, 51]),
    ((7920000,76658399),3,0,585,75,[3, 3, 5, 13],[66, 108, 183, 186, 261, 303, 378, 381, 456, 498, 573, 576, 651]),
    ((55199232,505945439),1,1,585,72,[3, 3, 5, 11, 13],[24, 57, 102, 174, 219, 252, 297, 369, 414, 447, 492, 564, 609]),
    ((279446112,2361078719),2,1,585,81,[3, 3, 5, 11, 13],[12, 51, 87, 126, 207, 246, 282, 321, 402, 441, 477, 516, 597]),
    ((2192965632,20851084799),7,0,585,78,[3, 3, 5, 13],[36, 48, 126, 153, 231, 243, 321, 348, 426, 438, 516, 543, 621]),
    ((17764319232,83567877119),8,0,585,111,[3, 3, 5, 13],[18, 24, 63, 174, 213, 219, 258, 369, 408, 414, 453, 564, 603]),
    ((47495872512,685387422719),6,1,585,66,[3, 3, 5, 11, 13],[42, 81, 147, 186, 237, 276, 342, 381, 432, 471, 537, 576, 627]),
    ((561230524800,7468766585279),1,3,585,60,[3, 3, 5, 11, 11, 11, 13],[24, 84, 102, 162, 219, 279, 297, 357, 414, 474, 492, 552, 609]),
    ((2512178380800,27047774650367),9,1,585,60,[3, 3, 5, 11, 13],[54, 72, 132, 189, 249, 267, 327, 384, 444, 462, 522, 579, 639])]
  · decide +kernel
  · decide +kernel

private theorem band_585_115 (n : ℕ) (hr : n%585=115) (large : 1612172<n) : n ∉ S := by
  apply catalog 585 115 n (by decide) hr large [
    ((1612173,3832919),1,0,585,115,[3, 3, 5, 13],[35, 100, 206, 271, 386, 440, 451, 505, 620]),
    ((2979328,7862399),3,0,195,46,[3, 5, 13],[19, 25, 64, 110, 149, 155, 175, 194, 214]),
    ((4901248,17886959),2,0,585,118,[3, 3, 5, 13],[50, 103, 193, 220, 310, 428, 518, 545, 635]),
    ((16195608,51891839),1,1,195,39,[3, 5, 11, 13],[1, 40, 41, 80, 106, 131, 145, 170, 196]),
    ((34265088,132088319),5,0,195,39,[3, 5, 13],[16, 55, 86, 125, 146, 151, 185, 190, 211]),
    ((110387200,532546559),6,0,195,35,[3, 5, 13],[8, 43, 73, 95, 125, 160, 173, 190, 203]),
    ((267655168,1287861119),5,0,585,109,[3, 3, 5, 13],[86, 185, 211, 320, 346, 445, 536, 580, 671]),
    ((1233543168,5192328959),6,0,585,117,[3, 3, 5, 13],[43, 160, 173, 268, 290, 385, 398, 515, 628]),
    ((4766924800,20851084799),7,0,585,115,[3, 3, 5, 13],[80, 134, 145, 199, 314, 379, 485, 550, 665]),
    ((20075511808,83567877119),8,0,585,118,[3, 3, 5, 13],[40, 67, 157, 275, 365, 392, 482, 535, 625]),
    ((66337210368,282291609599),7,1,195,39,[3, 5, 11, 13],[25, 50, 64, 89, 115, 154, 155, 194, 220]),
    ((244921207168,1233663631199),3,2,585,109,[3, 3, 5, 11, 11, 13],[94, 185, 229, 320, 419, 445, 554, 580, 679]),
    ((1096315568128,5357502259199),11,0,585,109,[3, 3, 5, 13],[5, 49, 140, 239, 265, 374, 400, 499, 590]),
    ((5052592816128,21432625643519),12,0,585,117,[3, 3, 5, 13],[70, 187, 200, 295, 317, 412, 425, 542, 655]),
    ((19525323980800,27047774650367),13,0,585,115,[3, 3, 5, 13],[35, 100, 206, 271, 386, 440, 451, 505, 620])]
  · decide +kernel
  · decide +kernel

private theorem band_585_135 (n : ℕ) (hr : n%585=135) (large : 1612172<n) : n ∉ S := by
  apply catalog 585 135 n (by decide) hr large [
    ((1612173,3832919),1,0,585,96,[3, 3, 5, 13],[6, 45, 66, 105, 201, 240, 261, 300, 396, 435, 456, 495, 591]),
    ((2664288,17886959),2,0,585,87,[3, 3, 5, 13],[3, 33, 120, 150, 198, 228, 315, 345, 393, 423, 510, 540, 588]),
    ((13799808,55598399),3,1,45,9,[3, 3, 5, 11],[0, 9, 15, 24, 30, 39, 45]),
    ((34265088,316854719),4,0,585,78,[3, 3, 5, 13],[30, 57, 135, 147, 225, 252, 330, 342, 420, 447, 525, 537, 615]),
    ((277567488,1287861119),5,0,585,111,[3, 3, 5, 13],[15, 126, 165, 171, 210, 321, 360, 366, 405, 516, 555, 561, 600]),
    ((742123008,10118908799),3,1,585,66,[3, 3, 5, 11, 13],[9, 60, 99, 165, 204, 255, 294, 360, 399, 450, 489, 555, 594]),
    ((3532750848,41824823039),4,1,585,72,[3, 3, 5, 11, 13],[30, 102, 147, 180, 225, 297, 342, 375, 420, 492, 537, 570, 615]),
    ((39252787200,685387422719),6,1,585,60,[3, 3, 5, 11, 13],[45, 105, 123, 183, 240, 300, 318, 378, 435, 495, 513, 573, 630]),
    ((679088935008,7468766585279),1,3,585,66,[3, 3, 5, 11, 11, 11, 13],[21, 60, 126, 165, 216, 255, 321, 360, 411, 450, 516, 555, 606]),
    ((3039735840768,27047774650367),9,1,585,66,[3, 3, 5, 11, 13],[30, 96, 135, 186, 225, 291, 330, 381, 420, 486, 525, 576, 615])]
  · decide +kernel
  · decide +kernel

private theorem band_585_171 (n : ℕ) (hr : n%585=171) (large : 1612172<n) : n ∉ S := by
  apply catalog 585 171 n (by decide) hr large [
    ((1612173,3832919),1,0,585,87,[3, 3, 5, 13],[12, 99, 129, 177, 207, 294, 324, 372, 402, 489, 519, 567, 597]),
    ((3449952,12972959),2,1,45,9,[3, 3, 5, 11],[6, 12, 21, 27, 36, 42, 51]),
    ((8566272,76658399),3,0,585,78,[3, 3, 5, 13],[3, 81, 93, 171, 198, 276, 288, 366, 393, 471, 483, 561, 588]),
    ((69391872,316854719),4,0,585,111,[3, 3, 5, 13],[99, 138, 144, 183, 294, 333, 339, 378, 489, 528, 534, 573, 684]),
    ((185530752,2361078719),2,1,585,66,[3, 3, 5, 11, 13],[36, 102, 141, 192, 231, 297, 336, 387, 426, 492, 531, 582, 621]),
    ((883187712,10118908799),3,1,585,72,[3, 3, 5, 11, 13],[18, 51, 96, 168, 213, 246, 291, 363, 408, 441, 486, 558, 603]),
    ((9813196800,169997667839),5,1,585,60,[3, 3, 5, 11, 13],[24, 42, 102, 159, 219, 237, 297, 354, 414, 432, 492, 549, 609]),
    ((115956720000,1233663631199),3,2,585,75,[3, 3, 5, 11, 11, 13],[33, 108, 111, 186, 228, 303, 306, 381, 423, 498, 501, 576, 618]),
    ((759933960192,11030959779839),8,1,585,66,[3, 3, 5, 11, 13],[3, 54, 93, 159, 198, 249, 288, 354, 393, 444, 483, 549, 588]),
    ((8979688396800,27047774650367),3,3,585,60,[3, 3, 5, 11, 11, 11, 13],[3, 63, 81, 141, 198, 258, 276, 336, 393, 453, 471, 531, 588])]
  · decide +kernel
  · decide +kernel

private theorem band_585_180 (n : ℕ) (hr : n%585=180) (large : 1612172<n) : n ∉ S := by
  apply catalog 585 180 n (by decide) hr large [
    ((1612173,2779919),1,1,45,9,[3, 3, 5, 11],[0, 6, 15, 21, 30, 36, 45]),
    ((2141568,17886959),2,0,585,78,[3, 3, 5, 13],[63, 90, 168, 180, 258, 285, 363, 375, 453, 480, 558, 570, 648]),
    ((17347968,76658399),3,0,585,111,[3, 3, 5, 13],[45, 84, 90, 129, 240, 279, 285, 324, 435, 474, 480, 519, 630]),
    ((46382688,505945439),1,1,585,66,[3, 3, 5, 11, 13],[15, 66, 105, 171, 210, 261, 300, 366, 405, 456, 495, 561, 600]),
    ((220796928,2361078719),2,1,585,72,[3, 3, 5, 11, 13],[33, 105, 150, 183, 228, 300, 345, 378, 423, 495, 540, 573, 618]),
    ((1117784448,10118908799),3,1,585,81,[3, 3, 5, 11, 13],[75, 114, 150, 189, 270, 309, 345, 384, 465, 504, 540, 579, 660]),
    ((8771862528,83567877119),8,0,585,78,[3, 3, 5, 13],[15, 27, 105, 132, 210, 222, 300, 327, 405, 417, 495, 522, 600]),
    ((71057276928,334598584319),9,0,585,111,[3, 3, 5, 13],[66, 105, 111, 150, 261, 300, 306, 345, 456, 495, 501, 540, 651]),
    ((189983490048,2752343193599),7,1,585,66,[3, 3, 5, 11, 13],[24, 90, 129, 180, 219, 285, 324, 375, 414, 480, 519, 570, 609]),
    ((2244922099200,27047774650367),2,3,585,60,[3, 3, 5, 11, 11, 11, 13],[18, 75, 135, 153, 213, 270, 330, 348, 408, 465, 525, 543, 603])]
  · decide +kernel
  · decide +kernel

private theorem band_585_225 (n : ℕ) (hr : n%585=225) (large : 1612172<n) : n ∉ S := by
  apply catalog 585 225 n (by decide) hr large [
    ((1612173,17886959),2,0,585,60,[3, 3, 5, 13],[48, 105, 165, 183, 243, 300, 360, 378, 438, 495, 555, 573, 633]),
    ((13799808,55598399),3,1,45,9,[3, 3, 5, 11],[0, 9, 15, 24, 30, 39, 45]),
    ((29196288,114566399),7,0,45,9,[3, 3, 5],[0, 9, 15, 24, 30, 39, 45]),
    ((98131968,1287861119),5,0,585,66,[3, 3, 5, 13],[6, 45, 96, 135, 201, 240, 291, 330, 396, 435, 486, 525, 591]),
    ((467140608,5192328959),6,0,585,72,[3, 3, 5, 13],[3, 48, 120, 165, 198, 243, 315, 360, 393, 438, 510, 555, 588]),
    ((5190451200,83567877119),8,0,585,60,[3, 3, 5, 13],[12, 30, 90, 147, 207, 225, 285, 342, 402, 420, 480, 537, 597]),
    ((61332480000,685387422719),6,1,585,75,[3, 3, 5, 11, 13],[15, 18, 93, 135, 210, 213, 288, 330, 405, 408, 483, 525, 600]),
    ((401948540928,5357502259199),11,0,585,66,[3, 3, 5, 13],[60, 99, 150, 189, 255, 294, 345, 384, 450, 489, 540, 579, 645]),
    ((4749587251200,27047774650367),6,2,585,60,[3, 3, 5, 11, 11, 13],[30, 90, 108, 168, 225, 285, 303, 363, 420, 480, 498, 558, 615])]
  · decide +kernel
  · decide +kernel

private theorem band_585_261 (n : ℕ) (hr : n%585=261) (large : 1612172<n) : n ∉ S := by
  apply catalog 585 261 n (by decide) hr large [
    ((1612173,3832919),1,0,585,117,[3, 3, 5, 13],[114, 192, 309, 387, 504, 582, 699]),
    ((3449952,12972959),2,1,45,9,[3, 3, 5, 11],[6, 12, 21, 27, 36, 42, 51]),
    ((7299072,28529279),6,0,45,9,[3, 3, 5],[6, 12, 21, 27, 36, 42, 51]),
    ((19274112,76658399),3,0,585,117,[3, 3, 5, 13],[48, 126, 243, 321, 438, 516, 633]),
    ((55199232,229806719),4,1,45,9,[3, 3, 5, 11],[3, 9, 18, 24, 33, 39, 48]),
    ((145760472,505945439),1,1,585,117,[3, 3, 5, 11, 13],[99, 177, 294, 372, 489, 567, 684]),
    ((417444192,1581620039),2,2,45,9,[3, 3, 5, 11, 11],[6, 12, 21, 27, 36, 42, 51]),
    ((883187712,3765864959),6,1,45,9,[3, 3, 5, 11],[6, 12, 21, 27, 36, 42, 51]),
    ((2332167552,10118908799),3,1,585,117,[3, 3, 5, 11, 13],[93, 171, 288, 366, 483, 561, 678]),
    ((6679107072,28017269279),4,2,45,9,[3, 3, 5, 11, 11],[3, 9, 18, 24, 33, 39, 48]),
    ((17637017112,61683181559),1,2,585,117,[3, 3, 5, 11, 11, 13],[9, 87, 204, 282, 399, 477, 594]),
    ((50510747232,191506835519),2,3,45,9,[3, 3, 5, 11, 11, 11],[6, 12, 21, 27, 36, 42, 51]),
    ((106865713152,459121703039),6,2,45,9,[3, 3, 5, 11, 11],[6, 12, 21, 27, 36, 42, 51]),
    ((282192273792,1233663631199),3,2,585,117,[3, 3, 5, 11, 11, 13],[51, 168, 246, 363, 441, 558, 636]),
    ((808171955712,3392406800639),4,3,45,9,[3, 3, 5, 11, 11, 11],[3, 9, 18, 24, 33, 39, 48]),
    ((2134079070552,7468766585279),1,3,585,117,[3, 3, 5, 11, 11, 11, 13],[54, 132, 249, 327, 444, 522, 639]),
    ((6111800415072,23173766015399),2,4,45,9,[3, 3, 5, 11, 11, 11, 11],[6, 12, 21, 27, 36, 42, 51]),
    ((20210371264512,27047774650367),13,0,585,117,[3, 3, 5, 13],[114, 192, 309, 387, 504, 582, 699])]
  · decide +kernel
  · decide +kernel

private theorem band_585_270 (n : ℕ) (hr : n%585=270) (large : 1612172<n) : n ∉ S := by
  apply catalog 585 270 n (by decide) hr large [
    ((1612173,3832919),1,0,585,66,[3, 3, 5, 13],[30, 81, 120, 186, 225, 276, 315, 381, 420, 471, 510, 576, 615]),
    ((1824768,17886959),2,0,585,72,[3, 3, 5, 13],[15, 60, 93, 138, 210, 255, 288, 333, 405, 450, 483, 528, 600]),
    ((9237888,76658399),3,0,585,81,[3, 3, 5, 13],[30, 69, 105, 144, 225, 264, 300, 339, 420, 459, 495, 534, 615]),
    ((75132288,337296959),3,1,117,21,[3, 3, 11, 13],[6, 24, 45, 63, 84, 102, 123]),
    ((239580000,2361078719),2,1,585,75,[3, 3, 5, 11, 13],[48, 90, 165, 168, 243, 285, 360, 363, 438, 480, 555, 558, 633]),
    ((1570111488,20851084799),7,0,585,66,[3, 3, 5, 13],[9, 75, 114, 165, 204, 270, 309, 360, 399, 465, 504, 555, 594]),
    ((18553075200,287854847279),2,2,585,60,[3, 3, 5, 11, 11, 13],[15, 33, 93, 150, 210, 228, 288, 345, 405, 423, 483, 540, 600]),
    ((83047219200,1339048488959),10,0,585,60,[3, 3, 5, 13],[45, 63, 123, 180, 240, 258, 318, 375, 435, 453, 513, 570, 630]),
    ((981319680000,11030959779839),8,1,585,75,[3, 3, 5, 11, 13],[27, 30, 105, 147, 222, 225, 300, 342, 417, 420, 495, 537, 612]),
    ((6431176654848,27047774650367),13,0,585,66,[3, 3, 5, 13],[30, 81, 120, 186, 225, 276, 315, 381, 420, 471, 510, 576, 615])]
  · decide +kernel
  · decide +kernel

private theorem band_585_351 (n : ℕ) (hr : n%585=351) (large : 1612172<n) : n ∉ S := by
  apply catalog 585 351 n (by decide) hr large [
    ((1612173,3832919),1,0,585,72,[3, 3, 5, 13],[39, 72, 117, 189, 234, 267, 312, 384, 429, 462, 507, 579, 624]),
    ((2309472,17886959),2,0,585,81,[3, 3, 5, 13],[36, 117, 156, 192, 231, 312, 351, 387, 426, 507, 546, 582, 621]),
    ((5068800,76658399),3,0,585,60,[3, 3, 5, 13],[18, 78, 96, 156, 213, 273, 291, 351, 408, 468, 486, 546, 603]),
    ((59895000,505945439),1,1,585,75,[3, 3, 5, 11, 13],[39, 42, 117, 159, 234, 237, 312, 354, 429, 432, 507, 549, 624]),
    ((392527872,5192328959),6,0,585,66,[3, 3, 5, 13],[12, 51, 117, 156, 207, 246, 312, 351, 402, 441, 507, 546, 597]),
    ((4638268800,61683181559),1,2,585,60,[3, 3, 5, 11, 11, 13],[39, 57, 117, 174, 234, 252, 312, 369, 429, 447, 507, 564, 624]),
    ((20761804800,334598584319),9,0,585,60,[3, 3, 5, 13],[39, 99, 117, 177, 234, 294, 312, 372, 429, 489, 507, 567, 624]),
    ((245329920000,2752343193599),7,1,585,75,[3, 3, 5, 11, 13],[36, 78, 153, 156, 231, 273, 348, 351, 426, 468, 543, 546, 621]),
    ((1607794163712,21432625643519),12,0,585,66,[3, 3, 5, 13],[39, 78, 144, 183, 234, 273, 339, 378, 429, 468, 534, 573, 624]),
    ((18998349004800,27047774650367),7,2,585,60,[3, 3, 5, 11, 11, 13],[21, 78, 138, 156, 216, 273, 333, 351, 411, 468, 528, 546, 606])]
  · decide +kernel
  · decide +kernel

private theorem band_585_405 (n : ℕ) (hr : n%585=405) (large : 1612172<n) : n ∉ S := by
  apply catalog 585 405 n (by decide) hr large [
    ((1612173,3832919),1,0,585,126,[3, 3, 5, 13],[21, 51, 60, 90, 216, 246, 255, 285, 411, 441, 450, 480, 606]),
    ((3662208,17886959),2,0,585,102,[3, 3, 5, 13],[30, 45, 108, 123, 225, 240, 303, 318, 420, 435, 498, 513, 615]),
    ((6133248,76658399),3,0,585,66,[3, 3, 5, 13],[15, 54, 120, 159, 210, 249, 315, 354, 405, 444, 510, 549, 600]),
    ((29196288,316854719),4,0,585,72,[3, 3, 5, 13],[27, 60, 105, 177, 222, 255, 300, 372, 417, 450, 495, 567, 612]),
    ((259129728,2361078719),2,1,585,78,[3, 3, 5, 11, 13],[63, 75, 153, 180, 258, 270, 348, 375, 453, 465, 543, 570, 648]),
    ((2099104128,10118908799),3,1,585,111,[3, 3, 5, 11, 13],[90, 129, 135, 174, 285, 324, 330, 369, 480, 519, 525, 564, 675]),
    ((5612305248,61683181559),1,2,585,66,[3, 3, 5, 11, 11, 13],[15, 81, 120, 171, 210, 276, 315, 366, 405, 471, 510, 561, 600]),
    ((25121783808,334598584319),9,0,585,66,[3, 3, 5, 13],[36, 75, 141, 180, 231, 270, 336, 375, 426, 465, 531, 570, 621]),
    ((296849203200,5099143008959),4,2,585,60,[3, 3, 5, 11, 11, 13],[15, 75, 132, 192, 210, 270, 327, 387, 405, 465, 522, 582, 600]),
    ((3507690780000,27047774650367),2,3,585,75,[3, 3, 5, 11, 11, 11, 13],[45, 48, 123, 165, 240, 243, 318, 360, 435, 438, 513, 555, 630])]
  · decide +kernel
  · decide +kernel

private theorem band_585_486 (n : ℕ) (hr : n%585=486) (large : 1612172<n) : n ∉ S := by
  apply catalog 585 486 n (by decide) hr large [
    ((1612173,3832919),1,0,585,60,[3, 3, 5, 13],[27, 84, 144, 162, 222, 279, 339, 357, 417, 474, 534, 552, 612]),
    ((3449952,12972959),2,1,45,9,[3, 3, 5, 11],[6, 12, 21, 27, 36, 42, 51]),
    ((7299072,28529279),6,0,45,9,[3, 3, 5],[6, 12, 21, 27, 36, 42, 51]),
    ((24532992,316854719),4,0,585,66,[3, 3, 5, 13],[18, 69, 108, 174, 213, 264, 303, 369, 408, 459, 498, 564, 603]),
    ((116785152,1287861119),5,0,585,72,[3, 3, 5, 13],[9, 54, 87, 132, 204, 249, 282, 327, 399, 444, 477, 522, 594]),
    ((1036518912,10118908799),3,1,585,78,[3, 3, 5, 11, 13],[21, 48, 126, 138, 216, 243, 321, 333, 411, 438, 516, 528, 606]),
    ((8396416512,41824823039),4,1,585,111,[3, 3, 5, 11, 13],[24, 63, 69, 108, 219, 258, 264, 303, 414, 453, 459, 498, 609]),
    ((22449220992,287854847279),2,2,585,66,[3, 3, 5, 11, 11, 13],[57, 96, 147, 186, 252, 291, 342, 381, 447, 486, 537, 576, 642]),
    ((100487135232,1339048488959),10,0,585,66,[3, 3, 5, 13],[21, 87, 126, 177, 216, 282, 321, 372, 411, 477, 516, 567, 606]),
    ((1187396812800,20725549004159),5,2,585,60,[3, 3, 5, 11, 11, 13],[12, 72, 129, 189, 207, 267, 324, 384, 402, 462, 519, 579, 597]),
    ((14030763120000,27047774650367),3,3,585,75,[3, 3, 5, 11, 11, 11, 13],[51, 93, 168, 171, 246, 288, 363, 366, 441, 483, 558, 561, 636])]
  · decide +kernel
  · decide +kernel

private theorem band_585_495 (n : ℕ) (hr : n%585=495) (large : 1612172<n) : n ∉ S := by
  apply catalog 585 495 n (by decide) hr large [
    ((1612173,2779919),1,1,45,9,[3, 3, 5, 11],[0, 6, 15, 21, 30, 36, 45]),
    ((1824768,7076159),5,0,45,9,[3, 3, 5],[0, 6, 15, 21, 30, 36, 45]),
    ((4818528,17886959),2,0,585,117,[3, 3, 5, 13],[18, 135, 213, 330, 408, 525, 603]),
    ((13799808,55598399),3,1,45,9,[3, 3, 5, 11],[0, 9, 15, 24, 30, 39, 45]),
    ((29196288,114566399),7,0,45,9,[3, 3, 5],[0, 9, 15, 24, 30, 39, 45]),
    ((104361048,338918579),1,2,45,9,[3, 3, 5, 11, 11],[0, 6, 15, 21, 30, 36, 45]),
    ((220796928,934053119),5,1,45,9,[3, 3, 5, 11],[0, 6, 15, 21, 30, 36, 45]),
    ((583041888,2361078719),2,1,585,117,[3, 3, 5, 11, 13],[30, 108, 225, 303, 420, 498, 615]),
    ((1669776768,6778371599),3,2,45,9,[3, 3, 5, 11, 11],[0, 9, 15, 24, 30, 39, 45]),
    ((3532750848,15122764799),7,1,45,9,[3, 3, 5, 11],[0, 9, 15, 24, 30, 39, 45]),
    ((9328670208,41824823039),4,1,585,117,[3, 3, 5, 11, 13],[27, 105, 222, 300, 417, 495, 612]),
    ((26716428288,113876642879),5,2,45,9,[3, 3, 5, 11, 11],[0, 6, 15, 21, 30, 36, 45]),
    ((70548068448,287854847279),2,2,585,117,[3, 3, 5, 11, 11, 13],[63, 180, 258, 375, 453, 570, 648]),
    ((202042988928,820743580799),3,3,45,9,[3, 3, 5, 11, 11, 11],[0, 9, 15, 24, 30, 39, 45]),
    ((427462852608,1843717075199),7,2,45,9,[3, 3, 5, 11, 11],[0, 9, 15, 24, 30, 39, 45]),
    ((1128769095168,5099143008959),4,2,585,117,[3, 3, 5, 11, 11, 13],[45, 162, 240, 357, 435, 552, 630]),
    ((5052592816128,21432625643519),12,0,585,117,[3, 3, 5, 13],[72, 150, 267, 345, 462, 540, 657]),
    ((18060305522688,27047774650367),6,2,585,117,[3, 3, 5, 11, 11, 13],[60, 138, 255, 333, 450, 528, 645])]
  · decide +kernel
  · decide +kernel

private theorem band_585_511 (n : ℕ) (hr : n%585=511) (large : 1612172<n) : n ∉ S := by
  apply catalog 585 511 n (by decide) hr large [
    ((1612173,3832919),1,0,585,133,[3, 3, 5, 13],[44, 109, 197, 262, 314, 379, 512, 577, 629]),
    ((1724800,7862399),3,0,195,35,[3, 5, 13],[11, 46, 76, 98, 128, 163, 176, 193, 206]),
    ((4182112,17886959),2,0,585,109,[3, 3, 5, 13],[22, 131, 157, 256, 347, 391, 482, 581, 607]),
    ((17036800,23569919),4,1,15,5,[3, 5, 11],[4, 8, 13, 14, 19]),
    ((19274112,76658399),3,0,585,117,[3, 3, 5, 13],[11, 128, 241, 358, 371, 466, 488, 583, 596]),
    ((74483200,316854719),4,0,585,115,[3, 3, 5, 13],[64, 179, 233, 244, 298, 413, 478, 584, 649]),
    ((313679872,1287861119),5,0,585,118,[3, 3, 5, 13],[32, 122, 149, 239, 292, 382, 409, 499, 617]),
    ((1036518912,4289725439),4,1,195,39,[3, 5, 11, 13],[8, 34, 59, 73, 98, 124, 163, 164, 203]),
    ((2192965632,8571064319),8,0,195,39,[3, 5, 13],[4, 38, 43, 64, 103, 134, 173, 194, 199]),
    ((7064780800,34317803519),9,0,195,35,[3, 5, 13],[2, 19, 32, 67, 97, 119, 149, 184, 197]),
    ((17129930752,83567877119),8,0,585,109,[3, 3, 5, 13],[4, 103, 194, 238, 329, 428, 454, 563, 589]),
    ((78946762752,334598584319),9,0,585,117,[3, 3, 5, 13],[2, 97, 119, 214, 227, 344, 457, 574, 587]),
    ((305083187200,1339048488959),10,0,585,115,[3, 3, 5, 13],[1, 107, 172, 287, 341, 352, 406, 521, 586]),
    ((1284832755712,5357502259199),11,0,585,118,[3, 3, 5, 13],[86, 176, 203, 293, 346, 436, 463, 553, 671]),
    ((4245581463552,18128656465919),10,1,195,39,[3, 5, 11, 13],[31, 32, 71, 97, 122, 136, 161, 187, 226]),
    ((15674957258752,27047774650367),6,2,585,109,[3, 3, 5, 11, 11, 13],[77, 121, 212, 311, 337, 446, 472, 571, 662])]
  · decide +kernel
  · decide +kernel

private theorem band_585_531 (n : ℕ) (hr : n%585=531) (large : 1612172<n) : n ∉ S := by
  apply catalog 585 531 n (by decide) hr large [
    ((1612173,17886959),2,0,585,66,[3, 3, 5, 13],[12, 51, 102, 141, 207, 246, 297, 336, 402, 441, 492, 531, 597]),
    ((7299072,76658399),3,0,585,72,[3, 3, 5, 13],[6, 51, 123, 168, 201, 246, 318, 363, 396, 441, 513, 558, 591]),
    ((64782432,505945439),1,1,585,78,[3, 3, 5, 11, 13],[27, 54, 132, 144, 222, 249, 327, 339, 417, 444, 522, 534, 612]),
    ((417444192,1581620039),2,2,45,9,[3, 3, 5, 11, 11],[6, 12, 21, 27, 36, 42, 51]),
    ((958320000,10118908799),3,1,585,75,[3, 3, 5, 11, 13],[33, 36, 111, 153, 228, 231, 306, 348, 423, 426, 501, 543, 618]),
    ((6280445952,83567877119),8,0,585,66,[3, 3, 5, 13],[54, 93, 144, 183, 249, 288, 339, 378, 444, 483, 534, 573, 639]),
    ((74212300800,1233663631199),3,2,585,60,[3, 3, 5, 11, 11, 13],[3, 21, 81, 138, 198, 216, 276, 333, 393, 411, 471, 528, 588]),
    ((876922695000,7468766585279),1,3,585,75,[3, 3, 5, 11, 11, 11, 13],[72, 114, 189, 192, 267, 309, 384, 387, 462, 504, 579, 582, 657]),
    ((5747000573952,27047774650367),6,2,585,66,[3, 3, 5, 11, 11, 13],[27, 66, 132, 171, 222, 261, 327, 366, 417, 456, 522, 561, 612])]
  · decide +kernel
  · decide +kernel

private theorem band_585_576 (n : ℕ) (hr : n%585=576) (large : 1612172<n) : n ∉ S := by
  apply catalog 585 576 n (by decide) hr large [
    ((1612173,3832919),1,0,585,75,[3, 3, 5, 13],[54, 57, 132, 174, 249, 252, 327, 369, 444, 447, 522, 564, 639]),
    ((3244032,17886959),2,0,585,96,[3, 3, 5, 13],[27, 66, 87, 126, 222, 261, 282, 321, 417, 456, 477, 516, 612]),
    ((10657152,76658399),3,0,585,87,[3, 3, 5, 13],[33, 63, 111, 141, 228, 258, 306, 336, 423, 453, 501, 531, 618]),
    ((38332800,505945439),1,1,585,60,[3, 3, 5, 11, 13],[12, 69, 129, 147, 207, 264, 324, 342, 402, 459, 519, 537, 597]),
    ((417444192,1581620039),2,2,45,9,[3, 3, 5, 11, 11],[6, 12, 21, 27, 36, 42, 51]),
    ((1110269952,5192328959),6,0,585,111,[3, 3, 5, 13],[42, 81, 87, 126, 237, 276, 282, 321, 432, 471, 477, 516, 627]),
    ((2968492032,41824823039),4,1,585,66,[3, 3, 5, 11, 13],[33, 99, 138, 189, 228, 294, 333, 384, 423, 489, 528, 579, 618]),
    ((14131003392,169997667839),5,1,585,72,[3, 3, 5, 11, 13],[69, 114, 147, 192, 264, 309, 342, 387, 459, 504, 537, 582, 654]),
    ((157011148800,2752343193599),7,1,585,60,[3, 3, 5, 11, 13],[48, 66, 126, 183, 243, 261, 321, 378, 438, 456, 516, 573, 633]),
    ((2716355740032,27047774650367),2,3,585,66,[3, 3, 5, 11, 11, 11, 13],[21, 72, 111, 177, 216, 267, 306, 372, 411, 462, 501, 567, 606])]
  · decide +kernel
  · decide +kernel

theorem class_585 (n : ℕ) (large : 1612172<n) (mem : n%585 ∈ [0, 31, 36, 115, 135, 171, 180, 225, 261, 270, 351, 405, 486, 495, 511, 531, 576]) : n ∉ S := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact band_585_0 n h large
  · exact band_585_31 n h large
  · exact band_585_36 n h large
  · exact band_585_115 n h large
  · exact band_585_135 n h large
  · exact band_585_171 n h large
  · exact band_585_180 n h large
  · exact band_585_225 n h large
  · exact band_585_261 n h large
  · exact band_585_270 n h large
  · exact band_585_351 n h large
  · exact band_585_405 n h large
  · exact band_585_486 n h large
  · exact band_585_495 n h large
  · exact band_585_511 n h large
  · exact band_585_531 n h large
  · exact band_585_576 n h large

private theorem band_819_0 (n : ℕ) (hr : n%819=0) (large : 1612172<n) : n ∉ S := by
  apply catalog 819 0 n (by decide) hr large [
    ((1612173,7154783),1,0,819,111,[3, 3, 7, 13],[0, 78, 189, 267, 273, 351, 462, 540, 546, 624, 735, 813, 819]),
    ((5068800,10561823),4,0,117,30,[3, 3, 13],[0, 9, 39, 48, 78, 87, 117]),
    ((9583200,24216191),2,1,63,15,[3, 3, 7, 11],[0, 15, 21, 36, 42, 57, 63]),
    ((18783072,78702623),2,1,117,21,[3, 3, 11, 13],[0, 21, 39, 60, 78, 99, 117]),
    ((34265088,591462143),4,0,819,78,[3, 3, 7, 13],[0, 78, 126, 204, 273, 351, 399, 477, 546, 624, 672, 750, 819]),
    ((568187928,2056106051),1,2,117,21,[3, 3, 11, 11, 13],[0, 18, 39, 57, 78, 96, 117]),
    ((1987172352,18888629759),3,1,819,108,[3, 3, 7, 11, 13],[0, 39, 147, 186, 273, 312, 420, 459, 546, 585, 693, 732, 819]),
    ((5894051328,78073003007),4,1,819,93,[3, 3, 7, 11, 13],[0, 93, 156, 210, 273, 366, 429, 483, 546, 639, 702, 756, 819]),
    ((70548068448,537329048255),2,2,819,117,[3, 3, 7, 11, 11, 13],[0, 9, 126, 156, 273, 282, 399, 429, 546, 555, 672, 702, 819]),
    ((140349800448,2499557179391),10,0,819,78,[3, 3, 7, 13],[0, 78, 147, 225, 273, 351, 420, 498, 546, 624, 693, 771, 819]),
    ((2327297753088,27047774650367),5,2,819,84,[3, 3, 7, 11, 11, 13],[0, 84, 156, 240, 273, 357, 429, 513, 546, 630, 702, 786, 819])]
  · decide +kernel
  · decide +kernel

private theorem band_819_49 (n : ℕ) (hr : n%819=49) (large : 1612172<n) : n ∉ S := by
  apply catalog 819 49 n (by decide) hr large [
    ((1612173,3424511),2,0,273,59,[3, 7, 13],[28, 67, 112, 119, 151, 158, 203, 242, 301]),
    ((3380608,14676479),3,0,273,49,[3, 7, 13],[14, 56, 79, 121, 170, 196, 212, 238, 287]),
    ((12573792,33388991),2,0,819,189,[3, 3, 7, 13],[119, 151, 340, 385, 515, 574, 704, 749, 938]),
    ((28792192,34594559),3,1,39,13,[3, 11, 13],[11, 19, 32, 37, 50]),
    ((33392128,43997183),4,1,21,7,[3, 7, 11],[2, 7, 14, 16, 23]),
    ((38798848,60662783),4,0,273,83,[3, 7, 13],[7, 28, 85, 98, 106, 119, 176, 197, 280]),
    ((59171200,143095679),3,0,819,205,[3, 3, 7, 13],[170, 287, 352, 469, 485, 602, 667, 784, 989]),
    ((60915712,246564863),5,0,273,52,[3, 7, 13],[14, 49, 53, 88, 140, 179, 196, 235, 287]),
    ((236396248,944431487),1,1,819,149,[3, 3, 7, 11, 13],[70, 128, 245, 317, 434, 583, 700, 772, 889]),
    ((357654528,2404007423),5,0,819,126,[3, 3, 7, 13],[88, 196, 322, 326, 452, 560, 686, 781, 907]),
    ((997036128,4407346943),2,1,819,153,[3, 3, 7, 11, 13],[35, 64, 217, 350, 386, 532, 568, 701, 854]),
    ((3532750848,7029614591),6,1,63,18,[3, 3, 7, 11],[4, 14, 32, 49, 67]),
    ((5018877952,15999320063),8,0,273,59,[3, 7, 13],[11, 70, 109, 154, 161, 193, 200, 245, 284]),
    ((13846970368,64059899903),9,0,273,49,[3, 7, 13],[35, 77, 100, 142, 191, 217, 233, 259, 308]),
    ((51502252032,155993370623),8,0,819,189,[3, 3, 7, 13],[11, 70, 200, 245, 434, 466, 655, 700, 830]),
    ((135555684352,317328979967),5,1,819,223,[3, 3, 7, 11, 13],[8, 71, 190, 253, 476, 539, 658, 721, 827]),
    ((222966734848,1279389855743),6,1,819,143,[3, 3, 7, 11, 13],[4, 95, 238, 329, 445, 536, 679, 770, 823]),
    ((968279031808,5137707294719),7,1,819,149,[3, 3, 7, 11, 13],[2, 119, 268, 385, 457, 574, 632, 749, 821]),
    ((4083859980288,20591124922367),8,1,819,153,[3, 3, 7, 11, 13],[1, 134, 287, 316, 469, 602, 638, 784, 820]),
    ((20557324091392,27047774650367),14,0,273,59,[3, 7, 13],[28, 67, 112, 119, 151, 158, 203, 242, 301])]
  · decide +kernel
  · decide +kernel

private theorem band_819_63 (n : ℕ) (hr : n%819=63) (large : 1612172<n) : n ∉ S := by
  apply catalog 819 63 n (by decide) hr large [
    ((1612173,7154783),1,0,819,132,[3, 3, 7, 13],[63, 126, 141, 204, 336, 399, 414, 477, 609, 672, 687, 750, 882]),
    ((5857632,33388991),2,0,819,129,[3, 3, 7, 13],[63, 102, 168, 207, 336, 375, 441, 480, 609, 648, 714, 753, 882]),
    ((9934848,143095679),3,0,819,84,[3, 3, 7, 13],[51, 84, 168, 240, 324, 357, 441, 513, 597, 630, 714, 786, 870]),
    ((117394200,944431487),1,1,819,105,[3, 3, 7, 11, 13],[93, 105, 210, 261, 366, 378, 483, 534, 639, 651, 756, 807, 912]),
    ((524776032,4407346943),2,1,819,111,[3, 3, 7, 11, 13],[105, 183, 189, 267, 378, 456, 462, 540, 651, 729, 735, 813, 924]),
    ((1233543168,9692347391),6,0,819,117,[3, 3, 7, 13],[21, 30, 147, 177, 294, 303, 420, 450, 567, 576, 693, 723, 840]),
    ((9091006848,41122121039),3,2,117,21,[3, 3, 11, 11, 13],[3, 21, 42, 60, 81, 99, 120]),
    ((40693137408,624584024063),9,0,819,84,[3, 3, 7, 13],[72, 105, 189, 261, 345, 378, 462, 534, 618, 651, 735, 807, 891]),
    ((480846643200,5137707294719),7,1,819,105,[3, 3, 7, 11, 13],[51, 63, 168, 219, 324, 336, 441, 492, 597, 609, 714, 765, 870]),
    ((5052592816128,27047774650367),12,0,819,117,[3, 3, 7, 13],[9, 126, 135, 252, 282, 399, 408, 525, 555, 672, 681, 798, 828])]
  · decide +kernel
  · decide +kernel

private theorem band_819_108 (n : ℕ) (hr : n%819=108) (large : 1612172<n) : n ∉ S := by
  apply catalog 819 108 n (by decide) hr large [
    ((1612173,7154783),1,0,819,114,[3, 3, 7, 13],[54, 96, 171, 213, 327, 369, 444, 486, 600, 642, 717, 759, 873]),
    ((6133248,24216191),2,1,63,12,[3, 3, 7, 11],[3, 12, 24, 33, 45, 54, 66]),
    ((16422912,143095679),3,0,819,108,[3, 3, 7, 13],[24, 111, 150, 258, 297, 384, 423, 531, 570, 657, 696, 804, 843]),
    ((48711168,591462143),4,0,819,93,[3, 3, 7, 13],[12, 75, 129, 192, 285, 348, 402, 465, 558, 621, 675, 738, 831]),
    ((583041888,4407346943),2,1,819,117,[3, 3, 7, 11, 13],[45, 54, 171, 201, 318, 327, 444, 474, 591, 600, 717, 747, 864]),
    ((2968492032,18888629759),3,1,819,132,[3, 3, 7, 11, 13],[27, 159, 222, 237, 300, 432, 495, 510, 573, 705, 768, 783, 846]),
    ((7838674272,115141938911),1,2,819,78,[3, 3, 7, 11, 11, 13],[33, 111, 180, 258, 306, 384, 453, 531, 579, 657, 726, 804, 852]),
    ((67268247552,624584024063),9,0,819,108,[3, 3, 7, 13],[6, 45, 132, 171, 279, 318, 405, 444, 552, 591, 678, 717, 825]),
    ((581824438272,2785338331775),6,2,117,21,[3, 3, 11, 11, 13],[12, 30, 51, 69, 90, 108, 129]),
    ((2388139573248,20591124922367),8,1,819,117,[3, 3, 7, 11, 13],[24, 33, 150, 180, 297, 306, 423, 453, 570, 579, 696, 726, 843]),
    ((19187229523968,27047774650367),13,0,819,114,[3, 3, 7, 13],[54, 96, 171, 213, 327, 369, 444, 486, 600, 642, 717, 759, 873])]
  · decide +kernel
  · decide +kernel

private theorem band_819_153 (n : ℕ) (hr : n%819=153) (large : 1612172<n) : n ∉ S := by
  apply catalog 819 153 n (by decide) hr large [
    ((1612173,1853279),3,1,9,3,[3, 3, 11],[0, 3, 6, 9]),
    ((1824768,2555279),3,0,117,36,[3, 3, 13],[27, 30, 66, 69, 105, 108, 144]),
    ((2483712,10561823),4,0,117,21,[3, 3, 13],[15, 33, 54, 72, 93, 111, 132]),
    ((9934848,13208831),5,0,63,21,[3, 3, 7],[9, 30, 51, 72]),
    ((12573792,33388991),2,0,819,189,[3, 3, 7, 13],[93, 177, 366, 450, 639, 723, 912]),
    ((20275200,42928703),5,0,117,30,[3, 3, 13],[27, 36, 66, 75, 105, 114, 144]),
    ((39739392,53254655),6,0,63,21,[3, 3, 7],[15, 36, 57, 78]),
    ((51904512,173077631),6,0,117,24,[3, 3, 13],[18, 33, 57, 72, 96, 111, 135]),
    ((75132288,337296959),3,1,117,21,[3, 3, 11, 13],[6, 24, 45, 63, 84, 102, 123]),
    ((262766592,695036159),7,0,117,27,[3, 3, 13],[9, 36, 48, 75, 87, 114, 126]),
    ((486807552,2404007423),5,0,819,147,[3, 3, 7, 13],[114, 261, 387, 534, 660, 807, 933]),
    ((2272751712,9595161575),2,2,117,21,[3, 3, 11, 11, 13],[15, 33, 54, 72, 93, 111, 132]),
    ((7948689408,22846247423),6,1,117,27,[3, 3, 11, 13],[3, 30, 42, 69, 81, 108, 120]),
    ((14725928448,78073003007),4,1,819,147,[3, 3, 7, 11, 13],[120, 246, 393, 519, 666, 792, 939]),
    ((68750739288,248958886175),1,3,117,21,[3, 3, 11, 11, 11, 13],[6, 24, 45, 63, 84, 102, 123]),
    ((212600881152,714420854783),12,0,117,24,[3, 3, 13],[6, 21, 45, 60, 84, 99, 123]),
    ((445459335552,2302838778239),3,2,819,147,[3, 3, 7, 11, 11, 13],[144, 270, 417, 543, 690, 816, 963]),
    ((1993963732992,10000670883839),11,0,819,147,[3, 3, 7, 13],[51, 198, 324, 471, 597, 744, 870]),
    ((9309191012352,27047774650367),8,2,117,21,[3, 3, 11, 11, 13],[6, 24, 45, 63, 84, 102, 123])]
  · decide +kernel
  · decide +kernel

private theorem band_819_171 (n : ℕ) (hr : n%819=171) (large : 1612172<n) : n ∉ S := by
  apply catalog 819 171 n (by decide) hr large [
    ((1612173,7154783),1,0,819,117,[3, 3, 7, 13],[12, 129, 138, 255, 285, 402, 411, 528, 558, 675, 684, 801, 831]),
    ((6133248,33388991),2,0,819,132,[3, 3, 7, 13],[6, 69, 201, 264, 279, 342, 474, 537, 552, 615, 747, 810, 825]),
    ((23430528,143095679),3,0,819,129,[3, 3, 7, 13],[3, 132, 171, 237, 276, 405, 444, 510, 549, 678, 717, 783, 822]),
    ((39739392,591462143),4,0,819,84,[3, 3, 7, 13],[66, 138, 222, 255, 339, 411, 495, 528, 612, 684, 768, 801, 885]),
    ((469576800,4407346943),2,1,819,105,[3, 3, 7, 11, 13],[24, 75, 180, 192, 297, 348, 453, 465, 570, 621, 726, 738, 843]),
    ((2099104128,18888629759),3,1,819,111,[3, 3, 7, 11, 13],[12, 90, 96, 174, 285, 363, 369, 447, 558, 636, 642, 720, 831]),
    ((10436104800,115141938911),1,2,819,90,[3, 3, 7, 11, 11, 13],[54, 132, 159, 237, 327, 405, 432, 510, 600, 678, 705, 783, 873]),
    ((66337210368,1279389855743),6,1,819,78,[3, 3, 7, 11, 13],[12, 90, 138, 216, 285, 363, 411, 489, 558, 636, 684, 762, 831]),
    ((1100011828608,13941697625855),1,3,819,84,[3, 3, 7, 11, 11, 11, 13],[12, 96, 129, 213, 285, 369, 402, 486, 558, 642, 675, 759, 831]),
    ((11410883371008,27047774650367),6,2,819,93,[3, 3, 7, 11, 11, 13],[33, 87, 150, 243, 306, 360, 423, 516, 579, 633, 696, 789, 852])]
  · decide +kernel
  · decide +kernel

private theorem band_819_234 (n : ℕ) (hr : n%819=234) (large : 1612172<n) : n ∉ S := by
  apply catalog 819 234 n (by decide) hr large [
    ((1612173,7154783),1,0,819,84,[3, 3, 7, 13],[33, 117, 150, 234, 306, 390, 423, 507, 579, 663, 696, 780, 852]),
    ((6133248,24216191),2,1,63,12,[3, 3, 7, 11],[3, 12, 24, 33, 45, 54, 66]),
    ((18783072,78702623),2,1,117,21,[3, 3, 11, 13],[0, 21, 39, 60, 78, 99, 117]),
    ((77096448,591462143),4,0,819,117,[3, 3, 7, 13],[87, 117, 234, 243, 360, 390, 507, 516, 633, 663, 780, 789, 906]),
    ((392527872,2404007423),5,0,819,132,[3, 3, 7, 13],[117, 180, 195, 258, 390, 453, 468, 531, 663, 726, 741, 804, 936]),
    ((1036518912,18888629759),3,1,819,78,[3, 3, 7, 11, 13],[69, 117, 195, 264, 342, 390, 468, 537, 615, 663, 741, 810, 888]),
    ((18553075200,52298902655),4,2,63,15,[3, 3, 7, 11, 11],[6, 12, 27, 33, 48, 54, 69]),
    ((30052915200,317328979967),5,1,819,105,[3, 3, 7, 11, 13],[66, 117, 222, 234, 339, 390, 495, 507, 612, 663, 768, 780, 885]),
    ((315787051008,2499557179391),10,0,819,117,[3, 3, 7, 13],[108, 117, 234, 264, 381, 390, 507, 537, 654, 663, 780, 810, 927]),
    ((2134079070552,13941697625855),1,3,819,117,[3, 3, 7, 11, 11, 11, 13],[108, 117, 234, 264, 381, 390, 507, 537, 654, 663, 780, 810, 927]),
    ((10417443176448,27047774650367),13,0,819,84,[3, 3, 7, 13],[33, 117, 150, 234, 306, 390, 423, 507, 579, 663, 696, 780, 852])]
  · decide +kernel
  · decide +kernel

private theorem band_819_252 (n : ℕ) (hr : n%819=252) (large : 1612172<n) : n ∉ S := by
  apply catalog 819 252 n (by decide) hr large [
    ((1612173,5189183),1,1,63,12,[3, 3, 7, 11],[0, 9, 21, 30, 42, 51, 63]),
    ((4105728,33388991),2,0,819,108,[3, 3, 7, 13],[42, 81, 189, 228, 315, 354, 462, 501, 588, 627, 735, 774, 861]),
    ((12177792,143095679),3,0,819,93,[3, 3, 7, 13],[21, 114, 177, 231, 294, 387, 450, 504, 567, 660, 723, 777, 840]),
    ((45619200,591462143),4,0,819,90,[3, 3, 7, 13],[57, 147, 225, 252, 330, 420, 498, 525, 603, 693, 771, 798, 876]),
    ((506880000,2404007423),5,0,819,150,[3, 3, 7, 13],[126, 165, 210, 249, 399, 438, 483, 522, 672, 711, 756, 795, 945]),
    ((1171095552,9692347391),6,0,819,114,[3, 3, 7, 13],[63, 105, 219, 261, 336, 378, 492, 534, 609, 651, 765, 807, 882]),
    ((4808466432,78073003007),4,1,819,84,[3, 3, 7, 11, 13],[30, 63, 147, 219, 303, 336, 420, 492, 576, 609, 693, 765, 849]),
    ((49880236032,624584024063),9,0,819,93,[3, 3, 7, 13],[42, 135, 198, 252, 315, 408, 471, 525, 588, 681, 744, 798, 861]),
    ((597034893312,5137707294719),7,1,819,117,[3, 3, 7, 11, 13],[42, 72, 189, 198, 315, 345, 462, 471, 588, 618, 735, 744, 861]),
    ((4796807380992,27047774650367),12,0,819,114,[3, 3, 7, 13],[51, 93, 168, 210, 324, 366, 441, 483, 597, 639, 714, 756, 870])]
  · decide +kernel
  · decide +kernel

private theorem band_819_297 (n : ℕ) (hr : n%819=297) (large : 1612172<n) : n ∉ S := by
  apply catalog 819 297 n (by decide) hr large [
    ((1612173,7154783),1,0,819,93,[3, 3, 7, 13],[24, 87, 180, 243, 297, 360, 453, 516, 570, 633, 726, 789, 843]),
    ((2851200,33388991),2,0,819,90,[3, 3, 7, 13],[12, 90, 180, 258, 285, 363, 453, 531, 558, 636, 726, 804, 831]),
    ((31680000,143095679),3,0,819,150,[3, 3, 7, 13],[6, 45, 90, 129, 279, 318, 363, 402, 552, 591, 636, 675, 825]),
    ((73193472,591462143),4,0,819,114,[3, 3, 7, 13],[3, 45, 159, 201, 276, 318, 432, 474, 549, 591, 705, 747, 822]),
    ((300529152,4407346943),2,1,819,84,[3, 3, 7, 11, 13],[33, 66, 150, 222, 306, 339, 423, 495, 579, 612, 696, 768, 852]),
    ((3117514752,38922024959),7,0,819,93,[3, 3, 7, 13],[54, 108, 171, 264, 327, 381, 444, 537, 600, 654, 717, 810, 873]),
    ((37314680832,317328979967),5,1,819,117,[3, 3, 7, 11, 13],[87, 96, 213, 243, 360, 369, 486, 516, 633, 642, 759, 789, 906]),
    ((299800461312,2499557179391),10,0,819,114,[3, 3, 7, 13],[33, 75, 150, 192, 306, 348, 423, 465, 579, 621, 696, 738, 852]),
    ((1230967406592,20591124922367),8,1,819,84,[3, 3, 7, 11, 13],[12, 45, 129, 201, 285, 318, 402, 474, 558, 591, 675, 747, 831]),
    ((12769340424192,27047774650367),13,0,819,93,[3, 3, 7, 13],[24, 87, 180, 243, 297, 360, 453, 516, 570, 633, 726, 789, 843])]
  · decide +kernel
  · decide +kernel

private theorem band_819_342 (n : ℕ) (hr : n%819=342) (large : 1612172<n) : n ∉ S := by
  apply catalog 819 342 n (by decide) hr large [
    ((1612173,2555279),3,0,117,30,[3, 3, 13],[24, 33, 63, 72, 102, 111, 141]),
    ((2483712,3249791),4,0,63,21,[3, 3, 7],[18, 39, 60, 81]),
    ((3244032,10561823),4,0,117,24,[3, 3, 13],[12, 36, 51, 75, 90, 114, 129]),
    ((4695768,16864847),1,1,117,21,[3, 3, 11, 13],[12, 30, 51, 69, 90, 108, 129]),
    ((16422912,42928703),5,0,117,27,[3, 3, 13],[6, 18, 45, 57, 84, 96, 123]),
    ((30425472,143095679),3,0,819,147,[3, 3, 7, 13],[141, 267, 414, 540, 687, 813, 960]),
    ((98131968,337296959),3,1,117,24,[3, 3, 11, 13],[3, 27, 42, 66, 81, 105, 120]),
    ((248371200,591462143),4,0,819,210,[3, 3, 7, 13],[207, 270, 480, 543, 753, 816, 1026]),
    ((496793088,1394160767),4,1,117,27,[3, 3, 11, 13],[21, 33, 60, 72, 99, 111, 138]),
    ((920370528,4407346943),2,1,819,147,[3, 3, 7, 11, 13],[123, 249, 396, 522, 669, 795, 942]),
    ((3218890752,9692347391),6,0,819,189,[3, 3, 7, 13],[120, 204, 393, 477, 666, 750, 939]),
    ((7513228800,18888629759),3,1,819,210,[3, 3, 7, 11, 13],[198, 261, 471, 534, 744, 807, 1017]),
    ((13287555072,44634949631),10,0,117,24,[3, 3, 13],[3, 27, 42, 66, 81, 105, 120]),
    ((27841208472,115141938911),1,2,819,147,[3, 3, 7, 11, 11, 13],[72, 219, 345, 492, 618, 765, 891]),
    ((97371445248,317328979967),5,1,819,189,[3, 3, 7, 11, 13],[186, 270, 459, 543, 732, 816, 1005]),
    ((124622733312,624584024063),9,0,819,147,[3, 3, 7, 13],[15, 162, 288, 435, 561, 708, 834]),
    ((581824438272,2785338331775),6,2,117,21,[3, 3, 11, 11, 13],[12, 30, 51, 69, 90, 108, 129]),
    ((2604360794112,11431780319231),14,0,117,21,[3, 3, 13],[9, 27, 48, 66, 87, 105, 126]),
    ((3769837682688,20591124922367),8,1,819,147,[3, 3, 7, 11, 13],[102, 228, 375, 501, 648, 774, 921]),
    ((17600189257728,27047774650367),5,3,117,21,[3, 3, 11, 11, 11, 13],[9, 27, 48, 66, 87, 105, 126])]
  · decide +kernel
  · decide +kernel

private theorem band_819_378 (n : ℕ) (hr : n%819=378) (large : 1612172<n) : n ∉ S := by
  apply catalog 819 378 n (by decide) hr large [
    ((1612173,5189183),1,1,63,12,[3, 3, 7, 11],[0, 9, 21, 30, 42, 51, 63]),
    ((3346200,7154783),1,0,819,195,[3, 3, 7, 13],[36, 231, 309, 504, 582, 777, 855]),
    ((6133248,7660223),4,1,9,3,[3, 3, 11],[0, 3, 6, 9]),
    ((7299072,13208831),5,0,63,18,[3, 3, 7],[0, 18, 21, 39, 42, 60, 63]),
    ((12976128,53254655),6,0,63,12,[3, 3, 7],[0, 9, 21, 30, 42, 51, 63]),
    ((34265088,143095679),3,0,819,156,[3, 3, 7, 13],[9, 126, 282, 399, 555, 672, 828]),
    ((98131968,428972543),4,1,63,12,[3, 3, 7, 11],[0, 9, 21, 30, 42, 51, 63]),
    ((259129728,944431487),1,1,819,156,[3, 3, 7, 11, 13],[21, 177, 294, 450, 567, 723, 840]),
    ((830472192,3431780351),9,0,63,12,[3, 3, 7],[0, 9, 21, 30, 42, 51, 63]),
    ((2192965632,9692347391),6,0,819,156,[3, 3, 7, 13],[84, 240, 357, 513, 630, 786, 903]),
    ((6280445952,28229160959),7,1,63,12,[3, 3, 7, 11],[0, 9, 21, 30, 42, 51, 63]),
    ((16584302592,78073003007),4,1,819,156,[3, 3, 7, 11, 13],[105, 261, 378, 534, 651, 807, 924]),
    ((53150220288,219821801471),12,0,63,12,[3, 3, 7],[0, 9, 21, 30, 42, 51, 63]),
    ((140349800448,624584024063),9,0,819,156,[3, 3, 7, 13],[30, 147, 303, 420, 576, 693, 849]),
    ((401948540928,1812865646591),10,1,63,12,[3, 3, 7, 11],[0, 9, 21, 30, 42, 51, 63]),
    ((1061395365888,5137707294719),7,1,819,156,[3, 3, 7, 11, 13],[135, 252, 408, 525, 681, 798, 954]),
    ((3401614098432,14070098165759),15,0,63,12,[3, 3, 7],[0, 9, 21, 30, 42, 51, 63]),
    ((8982387228672,27047774650367),12,0,819,156,[3, 3, 7, 13],[72, 189, 345, 462, 618, 735, 891])]
  · decide +kernel
  · decide +kernel

private theorem band_819_405 (n : ℕ) (hr : n%819=405) (large : 1612172<n) : n ∉ S := by
  apply catalog 819 405 n (by decide) hr large [
    ((1612173,2555279),3,0,117,27,[3, 3, 13],[3, 15, 42, 54, 81, 93, 120]),
    ((1901592,7154783),1,0,819,147,[3, 3, 7, 13],[60, 207, 333, 480, 606, 753, 879]),
    ((6133248,16864847),1,1,117,24,[3, 3, 11, 13],[9, 33, 48, 72, 87, 111, 126]),
    ((15523200,33388991),2,0,819,210,[3, 3, 7, 13],[30, 240, 303, 513, 576, 786, 849]),
    ((31049568,78702623),2,1,117,27,[3, 3, 11, 13],[24, 36, 63, 75, 102, 114, 141]),
    ((39739392,173077631),6,0,117,21,[3, 3, 13],[15, 36, 54, 75, 93, 114, 132]),
    ((158957568,213857279),7,0,63,21,[3, 3, 7],[18, 39, 60, 81]),
    ((201180672,591462143),4,0,819,189,[3, 3, 7, 13],[60, 144, 333, 417, 606, 690, 879]),
    ((469576800,944431487),1,1,819,210,[3, 3, 7, 11, 13],[204, 267, 477, 540, 750, 813, 1023]),
    ((830472192,2785595903),8,0,117,24,[3, 3, 13],[9, 33, 48, 72, 87, 111, 126]),
    ((1202116608,5666588927),5,1,117,21,[3, 3, 11, 13],[3, 24, 42, 63, 81, 102, 120]),
    ((4204265472,11153286143),9,0,117,27,[3, 3, 13],[24, 36, 63, 75, 102, 114, 141]),
    ((7788920832,38922024959),7,0,819,147,[3, 3, 7, 13],[18, 144, 291, 417, 564, 690, 837]),
    ((36364027392,169971433631),4,2,117,21,[3, 3, 11, 11, 13],[15, 36, 54, 75, 93, 114, 132]),
    ((162772549632,714420854783),12,0,117,21,[3, 3, 13],[3, 24, 42, 63, 81, 102, 120]),
    ((235614855168,1279389855743),6,1,819,147,[3, 3, 7, 11, 13],[51, 177, 324, 450, 597, 723, 870]),
    ((1100011828608,4979177723519),3,3,117,21,[3, 3, 11, 11, 11, 13],[3, 24, 42, 63, 81, 102, 120]),
    ((4923869626368,23573009940479),11,1,117,21,[3, 3, 11, 13],[15, 36, 54, 75, 93, 114, 132]),
    ((22988002295808,27047774650367),5,3,117,24,[3, 3, 11, 11, 11, 13],[6, 30, 45, 69, 84, 108, 123])]
  · decide +kernel
  · decide +kernel

private theorem band_819_468 (n : ℕ) (hr : n%819=468) (large : 1612172<n) : n ∉ S := by
  apply catalog 819 468 n (by decide) hr large [
    ((1612173,2555279),3,0,117,21,[3, 3, 13],[0, 18, 39, 57, 78, 96, 117]),
    ((2483712,3249791),4,0,63,21,[3, 3, 7],[18, 39, 60, 81]),
    ((3143448,7154783),1,0,819,189,[3, 3, 7, 13],[39, 228, 312, 501, 585, 774, 858]),
    ((5068800,10561823),4,0,117,30,[3, 3, 13],[0, 9, 39, 48, 78, 87, 117]),
    ((9934848,13208831),5,0,63,21,[3, 3, 7],[9, 30, 51, 72]),
    ((12976128,42928703),5,0,117,24,[3, 3, 13],[0, 24, 39, 63, 78, 102, 117]),
    ((18783072,78702623),2,1,117,21,[3, 3, 11, 13],[0, 21, 39, 60, 78, 99, 117]),
    ((65691648,173077631),6,0,117,27,[3, 3, 13],[0, 12, 39, 51, 78, 90, 117]),
    ((121701888,591462143),4,0,819,147,[3, 3, 7, 13],[39, 165, 312, 438, 585, 711, 858]),
    ((568187928,2056106051),1,2,117,21,[3, 3, 11, 11, 13],[0, 18, 39, 57, 78, 96, 117]),
    ((1987172352,5666588927),5,1,117,27,[3, 3, 11, 13],[0, 27, 39, 66, 78, 105, 117]),
    ((3681482112,18888629759),3,1,819,147,[3, 3, 7, 11, 13],[30, 156, 303, 429, 576, 702, 849]),
    ((11873968128,41122121039),3,2,117,24,[3, 3, 11, 11, 13],[0, 24, 39, 63, 78, 102, 117]),
    ((30052915200,78073003007),4,1,819,210,[3, 3, 7, 11, 13],[15, 78, 288, 351, 561, 624, 834]),
    ((76935462912,367698659327),8,1,117,21,[3, 3, 11, 13],[0, 18, 39, 57, 78, 96, 117]),
    ((359187535872,1161808135487),2,3,117,24,[3, 3, 11, 11, 11, 13],[0, 15, 39, 54, 78, 93, 117]),
    ((498490933248,2499557179391),10,0,819,147,[3, 3, 7, 13],[39, 186, 312, 459, 585, 732, 858]),
    ((2327297753088,11185216922879),7,2,117,21,[3, 3, 11, 11, 13],[0, 21, 39, 60, 78, 99, 117]),
    ((10417443176448,27047774650367),15,0,117,21,[3, 3, 13],[0, 18, 39, 57, 78, 96, 117])]
  · decide +kernel
  · decide +kernel

private theorem band_819_486 (n : ℕ) (hr : n%819=486) (large : 1612172<n) : n ∉ S := by
  apply catalog 819 486 n (by decide) hr large [
    ((1612173,7154783),1,0,819,135,[3, 3, 7, 13],[45, 66, 201, 222, 318, 339, 474, 495, 591, 612, 747, 768, 864]),
    ((2141568,33388991),2,0,819,78,[3, 3, 7, 13],[33, 111, 159, 237, 306, 384, 432, 510, 579, 657, 705, 783, 852]),
    ((24532992,78702623),2,1,117,24,[3, 3, 11, 13],[3, 18, 42, 57, 81, 96, 120]),
    ((62092800,591462143),4,0,819,105,[3, 3, 7, 13],[96, 108, 213, 264, 369, 381, 486, 537, 642, 654, 759, 810, 915]),
    ((368378208,4407346943),2,1,819,93,[3, 3, 7, 11, 13],[3, 96, 159, 213, 276, 369, 432, 486, 549, 642, 705, 759, 822]),
    ((1379980800,18888629759),3,1,819,90,[3, 3, 7, 11, 13],[48, 138, 216, 243, 321, 411, 489, 516, 594, 684, 762, 789, 867]),
    ((8771862528,155993370623),8,0,819,78,[3, 3, 7, 13],[6, 75, 153, 201, 279, 348, 426, 474, 552, 621, 699, 747, 825]),
    ((145456109568,2302838778239),3,2,819,84,[3, 3, 7, 11, 11, 13],[54, 87, 171, 243, 327, 360, 444, 516, 600, 633, 717, 789, 873]),
    ((1508877139968,20591124922367),8,1,819,93,[3, 3, 7, 11, 13],[75, 138, 192, 255, 348, 411, 465, 528, 621, 684, 738, 801, 894]),
    ((18060305522688,27047774650367),6,2,819,117,[3, 3, 7, 11, 11, 13],[45, 75, 192, 201, 318, 348, 465, 474, 591, 621, 738, 747, 864])]
  · decide +kernel
  · decide +kernel

private theorem band_819_504 (n : ℕ) (hr : n%819=504) (large : 1612172<n) : n ∉ S := by
  apply catalog 819 504 n (by decide) hr large [
    ((1612173,7154783),1,0,819,90,[3, 3, 7, 13],[42, 120, 147, 225, 315, 393, 420, 498, 588, 666, 693, 771, 861]),
    ((2483712,10561823),4,0,117,21,[3, 3, 13],[15, 33, 54, 72, 93, 111, 132]),
    ((7920000,33388991),2,0,819,150,[3, 3, 7, 13],[21, 60, 210, 249, 294, 333, 483, 522, 567, 606, 756, 795, 840]),
    ((18298368,143095679),3,0,819,114,[3, 3, 7, 13],[30, 105, 147, 261, 303, 378, 420, 534, 576, 651, 693, 807, 849]),
    ((75132288,944431487),1,1,819,84,[3, 3, 7, 11, 13],[63, 135, 219, 252, 336, 408, 492, 525, 609, 681, 765, 798, 882]),
    ((779378688,9692347391),6,0,819,93,[3, 3, 7, 13],[72, 135, 189, 252, 345, 408, 462, 525, 618, 681, 735, 798, 891]),
    ((9328670208,78073003007),4,1,819,117,[3, 3, 7, 11, 13],[42, 51, 168, 198, 315, 324, 441, 471, 588, 597, 714, 744, 861]),
    ((74950115328,624584024063),9,0,819,114,[3, 3, 7, 13],[9, 51, 126, 168, 282, 324, 399, 441, 555, 597, 672, 714, 828]),
    ((307741851648,5137707294719),7,1,819,84,[3, 3, 7, 11, 13],[21, 93, 177, 210, 294, 366, 450, 483, 567, 639, 723, 756, 840]),
    ((3192335106048,27047774650367),12,0,819,93,[3, 3, 7, 13],[21, 84, 177, 240, 294, 357, 450, 513, 567, 630, 723, 786, 840])]
  · decide +kernel
  · decide +kernel

private theorem band_819_612 (n : ℕ) (hr : n%819=612) (large : 1612172<n) : n ∉ S := by
  apply catalog 819 612 n (by decide) hr large [
    ((1612173,3249791),4,0,63,12,[3, 3, 7],[3, 12, 24, 33, 45, 54, 66]),
    ((2141568,7154783),1,0,819,156,[3, 3, 7, 13],[75, 192, 348, 465, 621, 738, 894]),
    ((6133248,24216191),2,1,63,12,[3, 3, 7, 11],[3, 12, 24, 33, 45, 54, 66]),
    ((13384800,33388991),2,0,819,195,[3, 3, 7, 13],[96, 174, 369, 447, 642, 720, 915]),
    ((29196288,53254655),6,0,63,18,[3, 3, 7],[3, 6, 24, 27, 45, 48, 66]),
    ((51904512,213857279),7,0,63,12,[3, 3, 7],[3, 12, 24, 33, 45, 54, 66]),
    ((137060352,591462143),4,0,819,156,[3, 3, 7, 13],[24, 180, 297, 453, 570, 726, 843]),
    ((392527872,1743565823),5,1,63,12,[3, 3, 7, 11],[3, 12, 24, 33, 45, 54, 66]),
    ((1036518912,4407346943),2,1,819,156,[3, 3, 7, 11, 13],[108, 264, 381, 537, 654, 810, 927]),
    ((3321888768,13733830655),10,0,63,12,[3, 3, 7],[3, 12, 24, 33, 45, 54, 66]),
    ((8771862528,38922024959),7,0,819,156,[3, 3, 7, 13],[3, 159, 276, 432, 549, 705, 822]),
    ((25121783808,113138049023),8,1,63,12,[3, 3, 7, 11],[3, 12, 24, 33, 45, 54, 66]),
    ((66337210368,317328979967),5,1,819,156,[3, 3, 7, 11, 13],[33, 150, 306, 423, 579, 696, 852]),
    ((212600881152,879340879871),13,0,63,12,[3, 3, 7],[3, 12, 24, 33, 45, 54, 66]),
    ((561399201792,2499557179391),10,0,819,156,[3, 3, 7, 13],[54, 171, 327, 444, 600, 717, 873]),
    ((1607794163712,7253233827839),11,1,63,12,[3, 3, 7, 11],[3, 12, 24, 33, 45, 54, 66]),
    ((4245581463552,20591124922367),8,1,819,156,[3, 3, 7, 11, 13],[87, 243, 360, 516, 633, 789, 906]),
    ((13606456393728,27047774650367),16,0,63,12,[3, 3, 7],[3, 12, 24, 33, 45, 54, 66])]
  · decide +kernel
  · decide +kernel

private theorem band_819_693 (n : ℕ) (hr : n%819=693) (large : 1612172<n) : n ∉ S := by
  apply catalog 819 693 n (by decide) hr large [
    ((1612173,5189183),1,1,63,12,[3, 3, 7, 11],[0, 9, 21, 30, 42, 51, 63]),
    ((4695768,16864847),1,1,117,21,[3, 3, 11, 13],[12, 30, 51, 69, 90, 108, 129]),
    ((12976128,53254655),6,0,63,12,[3, 3, 7],[0, 9, 21, 30, 42, 51, 63]),
    ((19274112,143095679),3,0,819,117,[3, 3, 7, 13],[63, 72, 189, 219, 336, 345, 462, 492, 609, 618, 735, 765, 882]),
    ((98131968,591462143),4,0,819,132,[3, 3, 7, 13],[36, 168, 231, 246, 309, 441, 504, 519, 582, 714, 777, 792, 855]),
    ((259129728,4407346943),2,1,819,78,[3, 3, 7, 11, 13],[15, 84, 162, 210, 288, 357, 435, 483, 561, 630, 708, 756, 834]),
    ((635830272,9692347391),6,0,819,84,[3, 3, 7, 13],[9, 42, 126, 198, 282, 315, 399, 471, 555, 588, 672, 744, 828]),
    ((7513228800,78073003007),4,1,819,105,[3, 3, 7, 11, 13],[21, 72, 177, 189, 294, 345, 450, 462, 567, 618, 723, 735, 840]),
    ((44573763168,537329048255),2,2,819,93,[3, 3, 7, 11, 11, 13],[51, 114, 168, 231, 324, 387, 441, 504, 597, 660, 714, 777, 870]),
    ((401948540928,2499557179391),10,0,819,132,[3, 3, 7, 13],[42, 105, 120, 183, 315, 378, 393, 456, 588, 651, 666, 729, 861]),
    ((1061395365888,20591124922367),8,1,819,78,[3, 3, 7, 11, 13],[63, 141, 189, 267, 336, 414, 462, 540, 609, 687, 735, 813, 882]),
    ((17600189257728,27047774650367),3,3,819,84,[3, 3, 7, 11, 11, 11, 13],[30, 114, 147, 231, 303, 387, 420, 504, 576, 660, 693, 777, 849])]
  · decide +kernel
  · decide +kernel

private theorem band_819_738 (n : ℕ) (hr : n%819=738) (large : 1612172<n) : n ∉ S := by
  apply catalog 819 738 n (by decide) hr large [
    ((1612173,7154783),1,0,819,105,[3, 3, 7, 13],[3, 108, 159, 264, 276, 381, 432, 537, 549, 654, 705, 810, 822]),
    ((4336992,33388991),2,0,819,111,[3, 3, 7, 13],[54, 132, 138, 216, 327, 405, 411, 489, 600, 678, 684, 762, 873]),
    ((29196288,53254655),6,0,63,18,[3, 3, 7],[3, 6, 24, 27, 45, 48, 66]),
    ((51904512,213857279),7,0,63,12,[3, 3, 7],[3, 12, 24, 33, 45, 54, 66]),
    ((137060352,2404007423),5,0,819,78,[3, 3, 7, 13],[27, 75, 153, 222, 300, 348, 426, 495, 573, 621, 699, 768, 846]),
    ((2272751712,9595161575),2,2,117,21,[3, 3, 11, 11, 13],[15, 33, 54, 72, 93, 111, 132]),
    ((7948689408,78073003007),4,1,819,108,[3, 3, 7, 11, 13],[3, 90, 129, 237, 276, 363, 402, 510, 549, 636, 675, 783, 822]),
    ((23576205312,317328979967),5,1,819,93,[3, 3, 7, 11, 13],[45, 138, 201, 255, 318, 411, 474, 528, 591, 684, 747, 801, 864]),
    ((282192273792,2302838778239),3,2,819,117,[3, 3, 7, 11, 11, 13],[66, 75, 192, 222, 339, 348, 465, 495, 612, 621, 738, 768, 885]),
    ((2267240988672,20591124922367),8,1,819,114,[3, 3, 7, 11, 13],[66, 108, 222, 264, 339, 381, 495, 537, 612, 654, 768, 810, 885]),
    ((16277254963200,27047774650367),13,0,819,105,[3, 3, 7, 13],[3, 108, 159, 264, 276, 381, 432, 537, 549, 654, 705, 810, 822])]
  · decide +kernel
  · decide +kernel

private theorem band_819_756 (n : ℕ) (hr : n%819=756) (large : 1612172<n) : n ∉ S := by
  apply catalog 819 756 n (by decide) hr large [
    ((1612173,7154783),1,0,819,78,[3, 3, 7, 13],[21, 99, 168, 246, 294, 372, 441, 519, 567, 645, 714, 792, 840]),
    ((6133248,16864847),1,1,117,24,[3, 3, 11, 13],[9, 33, 48, 72, 87, 111, 126]),
    ((15523200,143095679),3,0,819,105,[3, 3, 7, 13],[42, 93, 198, 210, 315, 366, 471, 483, 588, 639, 744, 756, 861]),
    ((92094552,944431487),1,1,819,93,[3, 3, 7, 11, 13],[9, 72, 126, 189, 282, 345, 399, 462, 555, 618, 672, 735, 828]),
    ((344995200,4407346943),2,1,819,90,[3, 3, 7, 11, 13],[36, 63, 141, 231, 309, 336, 414, 504, 582, 609, 687, 777, 855]),
    ((2192965632,38922024959),7,0,819,78,[3, 3, 7, 13],[57, 105, 183, 252, 330, 378, 456, 525, 603, 651, 729, 798, 876]),
    ((36364027392,537329048255),2,2,819,84,[3, 3, 7, 11, 11, 13],[21, 105, 177, 261, 294, 378, 450, 534, 567, 651, 723, 807, 840]),
    ((377219284992,5137707294719),7,1,819,93,[3, 3, 7, 11, 13],[30, 84, 147, 240, 303, 357, 420, 513, 576, 630, 693, 786, 849]),
    ((4515076380672,27047774650367),5,2,819,117,[3, 3, 7, 11, 11, 13],[105, 135, 252, 261, 378, 408, 525, 534, 651, 681, 798, 807, 924])]
  · decide +kernel
  · decide +kernel

theorem class_819 (n : ℕ) (large : 1612172<n) (mem : n%819 ∈ [0, 49, 63, 108, 153, 171, 234, 252, 297, 342, 378, 405, 468, 486, 504, 612, 693, 738, 756]) : n ∉ S := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact band_819_0 n h large
  · exact band_819_49 n h large
  · exact band_819_63 n h large
  · exact band_819_108 n h large
  · exact band_819_153 n h large
  · exact band_819_171 n h large
  · exact band_819_234 n h large
  · exact band_819_252 n h large
  · exact band_819_297 n h large
  · exact band_819_342 n h large
  · exact band_819_378 n h large
  · exact band_819_405 n h large
  · exact band_819_468 n h large
  · exact band_819_486 n h large
  · exact band_819_504 n h large
  · exact band_819_612 n h large
  · exact band_819_693 n h large
  · exact band_819_738 n h large
  · exact band_819_756 n h large

private theorem band_1365_1 (n : ℕ) (hr : n%1365=1) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 1 n (by decide) hr large [
    ((1612173,2419199),3,0,105,20,[3, 5, 7],[11, 26, 46, 53, 61, 68, 88, 103, 116]),
    ((2252800,2926079),6,0,15,5,[3, 5],[1, 2, 7, 11, 16]),
    ((2483712,9999359),4,0,105,21,[3, 5, 7],[13, 23, 34, 44, 58, 79, 83, 104, 118]),
    ((6558552,22014719),1,0,1365,273,[3, 5, 7, 13],[62, 244, 517, 569, 842, 1024, 1154, 1297, 1427]),
    ((18783072,74511359),2,1,105,21,[3, 5, 7, 11],[2, 16, 37, 41, 62, 76, 86, 97, 107]),
    ((46638592,102735359),2,0,1365,364,[3, 5, 7, 13],[31, 122, 421, 512, 577, 941, 967, 1331, 1396]),
    ((95180800,132088319),5,0,195,65,[3, 5, 13],[64, 77, 142, 194, 259]),
    ((104169472,163860479),6,0,105,34,[3, 5, 7],[11, 26, 32, 46, 47, 61, 67, 82, 116]),
    ((133568512,319334399),3,1,105,28,[3, 5, 7, 11],[1, 8, 31, 38, 43, 71, 73, 101, 106]),
    ((275072512,440294399),3,0,1365,442,[3, 5, 7, 13],[61, 256, 698, 893, 971, 1153, 1166, 1348, 1426]),
    ((369098752,658022399),7,0,105,32,[3, 5, 7],[13, 16, 23, 41, 58, 76, 83, 86, 118]),
    ((635830272,2637250559),8,0,105,21,[3, 5, 7],[8, 29, 38, 43, 59, 64, 73, 94, 113]),
    ((2306867200,10559324159),9,0,105,20,[3, 5, 7],[4, 19, 32, 47, 67, 74, 82, 89, 109]),
    ((10173284352,42257940479),10,0,105,21,[3, 5, 7],[2, 16, 37, 41, 62, 76, 86, 97, 107]),
    ((36364027392,160919700479),4,2,105,21,[3, 5, 7, 11, 11],[8, 29, 38, 43, 59, 64, 73, 94, 113]),
    ((131932979200,654060718079),5,2,105,20,[3, 5, 7, 11, 11],[4, 19, 32, 47, 67, 74, 82, 89, 109]),
    ((581824438272,2637006704639),6,2,105,21,[3, 5, 7, 11, 11],[2, 16, 37, 41, 62, 76, 86, 97, 107]),
    ((2604360794112,10822987284479),14,0,105,21,[3, 5, 7],[1, 17, 22, 31, 52, 71, 92, 101, 106]),
    ((9448928051200,27047774650367),15,0,105,20,[3, 5, 7],[11, 26, 46, 53, 61, 68, 88, 103, 116])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_10 (n : ℕ) (hr : n%1365=10) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 10 n (by decide) hr large [
    ((1612173,2419199),3,0,105,21,[3, 5, 7],[10, 20, 34, 55, 59, 80, 94, 104, 115]),
    ((2141568,7862399),3,0,195,39,[3, 5, 13],[4, 14, 40, 79, 95, 134, 160, 170, 199]),
    ((5903128,22014719),1,0,1365,259,[3, 5, 7, 13],[185, 250, 290, 341, 355, 446, 640, 731, 745, 796, 836, 901, 1160, 1186, 1265, 1291, 1550]),
    ((12441088,102735359),2,0,1365,188,[3, 5, 7, 13],[125, 145, 223, 320, 398, 418, 580, 593, 775, 853, 860, 1048, 1055, 1133, 1315, 1328, 1490]),
    ((102263392,452035583),2,1,273,49,[3, 7, 11, 13],[38, 61, 103, 152, 178, 194, 220, 269, 311]),
    ((404512768,1819883519),4,0,1365,268,[3, 5, 7, 13],[80, 145, 215, 262, 332, 397, 535, 605, 670, 782, 787, 1055, 1060, 1172, 1237, 1307, 1445]),
    ((1789928800,13561067519),2,1,1365,205,[3, 5, 7, 11, 13],[38, 103, 178, 220, 425, 493, 698, 740, 815, 880, 1013, 1088, 1130, 1153, 1195, 1270, 1403]),
    ((9731590528,58118860799),3,1,1365,239,[3, 5, 7, 11, 13],[19, 89, 110, 349, 370, 440, 544, 565, 635, 734, 895, 929, 1090, 1189, 1259, 1280, 1384]),
    ((50958696448,479979601919),8,0,1365,188,[3, 5, 7, 13],[5, 167, 187, 265, 362, 440, 460, 622, 635, 817, 895, 902, 1090, 1097, 1175, 1357, 1370]),
    ((418870853632,2111910248447),8,1,273,49,[3, 7, 11, 13],[17, 40, 82, 131, 157, 173, 199, 248, 290]),
    ((1656884297728,7690945167359),10,0,1365,268,[3, 5, 7, 13],[110, 115, 383, 388, 500, 565, 635, 773, 838, 908, 955, 1025, 1090, 1228, 1298, 1363, 1475]),
    ((7331548364800,27047774650367),8,1,1365,205,[3, 5, 7, 11, 13],[17, 40, 82, 157, 290, 355, 430, 472, 677, 745, 950, 992, 1067, 1132, 1265, 1340, 1382])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_70 (n : ℕ) (hr : n%1365=70) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 70 n (by decide) hr large [
    ((1612173,3424511),2,0,273,52,[3, 7, 13],[7, 46, 98, 133, 137, 172, 224, 263, 280]),
    ((2252800,9999359),4,0,105,20,[3, 5, 7],[7, 22, 35, 50, 70, 77, 85, 92, 112]),
    ((9934848,40642559),5,0,105,21,[3, 5, 7],[11, 25, 35, 46, 56, 70, 91, 95, 116]),
    ((11152768,102735359),2,0,1365,178,[3, 5, 7, 13],[98, 133, 263, 280, 410, 445, 553, 683, 718, 770, 865, 1043, 1138, 1190, 1225, 1355, 1463]),
    ((47669248,440294399),3,0,1365,184,[3, 5, 7, 13],[49, 140, 205, 359, 385, 569, 595, 749, 814, 905, 959, 1024, 1115, 1204, 1295, 1360, 1414]),
    ((259129728,1037836799),3,1,195,39,[3, 5, 11, 13],[34, 35, 74, 100, 125, 139, 164, 190, 229]),
    ((506880000,2485217279),6,0,455,75,[5, 7, 13],[63, 105, 128, 170, 245, 310, 378, 443, 518]),
    ((2292471808,13561067519),2,1,1365,232,[3, 5, 7, 11, 13],[70, 133, 148, 343, 575, 770, 785, 848, 980, 1030, 1043, 1058, 1225, 1240, 1253, 1303, 1435]),
    ((9227468800,42257940479),10,0,105,20,[3, 5, 7],[8, 28, 35, 43, 50, 70, 85, 98, 113]),
    ((20870080000,240224624639),4,1,1365,175,[3, 5, 7, 11, 13],[37, 212, 245, 310, 427, 485, 602, 667, 700, 875, 940, 947, 1057, 1220, 1330, 1337, 1402]),
    ((195253239808,1921796997119),9,0,1365,184,[3, 5, 7, 13],[16, 70, 161, 226, 380, 406, 590, 616, 770, 835, 926, 980, 1045, 1136, 1225, 1316, 1381]),
    ((1616178995200,8570271790079),6,2,195,35,[3, 5, 11, 11, 13],[10, 23, 58, 88, 110, 140, 175, 188, 205]),
    ((3745434266200,27047774650367),1,3,1365,155,[3, 5, 7, 11, 11, 11, 13],[35, 190, 281, 295, 385, 386, 476, 490, 581, 736, 841, 931, 1036, 1100, 1205, 1295, 1400])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_106 (n : ℕ) (hr : n%1365=106) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 106 n (by decide) hr large [
    ((1612173,3424511),2,0,273,63,[3, 7, 13],[17, 43, 71, 134, 136, 199, 227, 253, 290]),
    ((2788192,22014719),1,0,1365,178,[3, 5, 7, 13],[34, 142, 272, 307, 359, 454, 632, 727, 779, 814, 944, 1052, 1087, 1217, 1234, 1364, 1399]),
    ((11917312,102735359),2,0,1365,184,[3, 5, 7, 13],[17, 71, 136, 227, 316, 407, 472, 526, 617, 682, 836, 862, 1046, 1072, 1226, 1291, 1382]),
    ((54089728,246564863),5,0,273,49,[3, 7, 13],[17, 43, 59, 85, 134, 176, 199, 241, 290]),
    ((126720000,616412159),5,0,455,75,[5, 7, 13],[17, 59, 134, 199, 267, 332, 407, 449, 472]),
    ((573117952,2905943039),1,1,1365,232,[3, 5, 7, 11, 13],[74, 124, 137, 152, 319, 334, 347, 397, 529, 592, 607, 802, 1034, 1229, 1244, 1307, 1439]),
    ((2306867200,10559324159),9,0,105,20,[3, 5, 7],[4, 19, 32, 47, 67, 74, 82, 89, 109]),
    ((5217520000,58118860799),3,1,1365,175,[3, 5, 7, 11, 13],[31, 38, 148, 311, 421, 428, 493, 668, 701, 766, 883, 941, 1058, 1123, 1156, 1331, 1396]),
    ((48813309952,479979601919),8,0,1365,184,[3, 5, 7, 13],[59, 113, 178, 269, 358, 449, 514, 568, 659, 724, 878, 904, 1088, 1114, 1268, 1333, 1424]),
    ((404044748800,2125697333759),5,2,195,35,[3, 5, 11, 11, 13],[14, 44, 79, 92, 109, 122, 157, 187, 209]),
    ((1808583884800,8793408798719),13,0,195,35,[3, 5, 13],[34, 47, 64, 77, 112, 142, 164, 194, 229]),
    ((3507690780000,27047774650367),1,3,1365,150,[3, 5, 7, 11, 11, 11, 13],[44, 142, 272, 317, 454, 499, 629, 727, 772, 779, 902, 1052, 1084, 1234, 1357, 1364, 1409])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_115 (n : ℕ) (hr : n%1365=115) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 115 n (by decide) hr large [
    ((1612173,2419199),3,0,105,21,[3, 5, 7],[10, 20, 34, 55, 59, 80, 94, 104, 115]),
    ((2087008,3424511),2,0,273,77,[3, 7, 13],[76, 89, 103, 167, 181, 194, 271, 272, 349]),
    ((2979328,22014719),1,0,1365,184,[3, 5, 7, 13],[61, 115, 206, 271, 425, 451, 635, 661, 815, 880, 971, 1025, 1090, 1181, 1270, 1361, 1426]),
    ((13522432,60662783),4,0,273,49,[3, 7, 13],[19, 68, 94, 110, 136, 185, 227, 250, 292]),
    ((31680000,151656959),4,0,455,75,[5, 7, 13],[45, 110, 185, 227, 250, 292, 367, 432, 500]),
    ((110387200,532546559),6,0,195,35,[3, 5, 13],[8, 43, 73, 95, 125, 160, 173, 190, 203]),
    ((236684800,1819883519),4,0,1365,205,[3, 5, 7, 13],[110, 185, 227, 250, 292, 367, 500, 565, 640, 682, 887, 955, 1160, 1202, 1277, 1342, 1475]),
    ((1304380000,13561067519),2,1,1365,175,[3, 5, 7, 11, 13],[40, 215, 248, 313, 430, 488, 605, 670, 703, 878, 943, 950, 1060, 1223, 1333, 1340, 1405]),
    ((12203327488,119760076799),7,0,1365,184,[3, 5, 7, 13],[80, 145, 199, 290, 355, 509, 535, 719, 745, 899, 964, 1055, 1109, 1174, 1265, 1354, 1445]),
    ((117932818432,526944337919),7,1,273,52,[3, 7, 11, 13],[38, 76, 115, 167, 181, 206, 220, 272, 311]),
    ((452145971200,2198218014719),12,0,195,35,[3, 5, 13],[5, 22, 35, 70, 100, 122, 152, 187, 200]),
    ((969460940800,7690945167359),10,0,1365,205,[3, 5, 7, 13],[10, 215, 283, 488, 530, 605, 670, 803, 878, 920, 943, 985, 1060, 1193, 1258, 1333, 1375]),
    ((5342740480000,27047774650367),8,1,1365,175,[3, 5, 7, 11, 13],[110, 220, 227, 292, 467, 500, 565, 682, 740, 857, 922, 955, 1130, 1195, 1202, 1312, 1475])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_301 (n : ℕ) (hr : n%1365=301) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 301 n (by decide) hr large [
    ((1612173,2419199),3,0,105,28,[3, 5, 7],[16, 23, 28, 56, 58, 86, 91, 98, 121]),
    ((2252800,3424511),2,0,273,80,[3, 7, 13],[4, 32, 56, 95, 175, 214, 238, 266, 277]),
    ((3346200,22014719),1,0,1365,195,[3, 5, 7, 13],[64, 77, 112, 259, 337, 532, 554, 749, 827, 974, 1009, 1022, 1169, 1204, 1247, 1282, 1429]),
    ((15523200,102735359),2,0,1365,210,[3, 5, 7, 13],[32, 56, 266, 277, 487, 511, 602, 641, 721, 812, 851, 1057, 1096, 1187, 1267, 1306, 1397]),
    ((39739392,440294399),3,0,1365,168,[3, 5, 7, 13],[16, 28, 133, 301, 406, 548, 653, 821, 926, 938, 1003, 1043, 1108, 1211, 1276, 1316, 1381]),
    ((201180672,1819883519),4,0,1365,189,[3, 5, 7, 13],[8, 14, 203, 274, 463, 469, 554, 638, 658, 749, 833, 1009, 1093, 1184, 1204, 1288, 1373]),
    ((1023272800,13561067519),2,1,1365,155,[3, 5, 7, 11, 13],[127, 232, 322, 427, 491, 596, 686, 791, 946, 1037, 1051, 1141, 1142, 1232, 1246, 1337, 1492]),
    ((3833280000,58118860799),3,1,1365,150,[3, 5, 7, 11, 13],[116, 161, 298, 343, 473, 571, 616, 623, 746, 896, 928, 1078, 1201, 1208, 1253, 1351, 1481]),
    ((36364027392,354282888959),1,2,1365,168,[3, 5, 7, 11, 11, 13],[67, 119, 172, 224, 392, 497, 574, 679, 704, 809, 847, 952, 977, 1082, 1159, 1264, 1432]),
    ((162772549632,1921796997119),9,0,1365,168,[3, 5, 7, 13],[37, 49, 154, 322, 427, 569, 674, 842, 947, 959, 1024, 1064, 1129, 1232, 1297, 1337, 1402]),
    ((1808583884800,8793408798719),13,0,195,35,[3, 5, 13],[34, 47, 64, 77, 112, 142, 164, 194, 229]),
    ((4191325388800,27047774650367),8,1,1365,155,[3, 5, 7, 11, 13],[28, 29, 119, 133, 224, 379, 484, 574, 679, 743, 848, 938, 1043, 1198, 1289, 1303, 1393])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_316 (n : ℕ) (hr : n%1365=316) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 316 n (by decide) hr large [
    ((1612173,2419199),3,0,105,20,[3, 5, 7],[11, 26, 46, 53, 61, 68, 88, 103, 116]),
    ((1724800,7862399),3,0,195,35,[3, 5, 13],[11, 46, 76, 98, 128, 163, 176, 193, 206]),
    ((6086872,22014719),1,0,1365,263,[3, 5, 7, 13],[2, 44, 184, 314, 317, 457, 499, 587, 629, 769, 772, 902, 1042, 1084, 1094, 1357, 1367]),
    ((18783072,74511359),2,1,105,21,[3, 5, 7, 11],[2, 16, 37, 41, 62, 76, 86, 97, 107]),
    ((53539200,440294399),3,0,1365,195,[3, 5, 7, 13],[11, 46, 193, 271, 466, 488, 683, 761, 908, 943, 956, 1103, 1138, 1181, 1216, 1363, 1376]),
    ((352704352,2905943039),1,1,1365,182,[3, 5, 7, 11, 13],[4, 82, 194, 277, 389, 467, 649, 662, 719, 844, 914, 922, 992, 1117, 1174, 1187, 1369]),
    ((2332167552,13561067519),2,1,1365,234,[3, 5, 7, 11, 13],[2, 41, 97, 331, 422, 457, 461, 496, 587, 821, 877, 916, 1007, 1042, 1241, 1276, 1367]),
    ((7513228800,58118860799),3,1,1365,210,[3, 5, 7, 11, 13],[1, 211, 248, 458, 521, 638, 703, 731, 848, 911, 913, 976, 1093, 1121, 1186, 1303, 1366]),
    ((55741683712,354282888959),1,2,1365,208,[3, 5, 7, 11, 11, 13],[59, 232, 332, 449, 479, 514, 722, 752, 787, 869, 904, 934, 1142, 1177, 1207, 1324, 1424]),
    ((219296563200,1921796997119),9,0,1365,195,[3, 5, 7, 13],[19, 32, 67, 214, 292, 487, 509, 704, 782, 929, 964, 977, 1124, 1159, 1202, 1237, 1384]),
    ((1444677025792,15808330137599),7,1,1365,182,[3, 5, 7, 11, 13],[53, 61, 131, 256, 313, 326, 508, 586, 698, 781, 893, 971, 1153, 1166, 1223, 1348, 1418]),
    ((13184576520192,27047774650367),12,0,1365,189,[3, 5, 7, 13],[4, 88, 173, 179, 368, 439, 628, 634, 719, 803, 823, 914, 998, 1174, 1258, 1349, 1369])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_325 (n : ℕ) (hr : n%1365=325) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 325 n (by decide) hr large [
    ((1612173,3424511),2,0,273,62,[3, 7, 13],[13, 26, 62, 104, 166, 208, 244, 257, 286]),
    ((3143448,22014719),1,0,1365,189,[3, 5, 7, 13],[26, 215, 241, 325, 416, 481, 605, 670, 761, 845, 871, 1060, 1151, 1216, 1235, 1300, 1391]),
    ((13384800,102735359),2,0,1365,195,[3, 5, 7, 13],[13, 208, 335, 530, 608, 650, 790, 803, 845, 923, 985, 1063, 1105, 1118, 1258, 1300, 1378]),
    ((77096448,440294399),3,0,1365,234,[3, 5, 7, 13],[104, 265, 304, 325, 395, 559, 629, 650, 689, 850, 1084, 1105, 1144, 1175, 1214, 1235, 1469]),
    ((364427800,2905943039),1,1,1365,185,[3, 5, 7, 11, 13],[55, 146, 185, 286, 325, 416, 601, 640, 650, 731, 871, 965, 1105, 1186, 1196, 1235, 1420]),
    ((2543321088,29822607359),6,0,1365,168,[3, 5, 7, 13],[13, 38, 143, 220, 325, 493, 545, 598, 650, 818, 923, 1000, 1105, 1130, 1235, 1273, 1378]),
    ((22573078528,240224624639),4,1,1365,182,[3, 5, 7, 11, 13],[52, 80, 262, 325, 377, 535, 587, 650, 832, 860, 962, 1042, 1105, 1172, 1235, 1315, 1417]),
    ((163287676288,1653320148479),2,2,1365,178,[3, 5, 7, 11, 11, 13],[13, 143, 178, 230, 325, 503, 598, 650, 685, 815, 923, 958, 1088, 1105, 1235, 1270, 1378]),
    ((1492696268800,15808330137599),7,1,1365,185,[3, 5, 7, 11, 13],[10, 104, 244, 325, 335, 374, 559, 650, 689, 790, 829, 920, 1105, 1144, 1154, 1235, 1375]),
    ((10417443176448,27047774650367),12,0,1365,168,[3, 5, 7, 13],[52, 157, 325, 377, 430, 482, 650, 755, 832, 937, 962, 1067, 1105, 1210, 1235, 1340, 1417])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_400 (n : ℕ) (hr : n%1365=400) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 400 n (by decide) hr large [
    ((1612173,3424511),2,0,273,65,[3, 7, 13],[8, 73, 80, 106, 164, 190, 197, 262, 281]),
    ((2141568,7862399),3,0,195,39,[3, 5, 13],[4, 14, 40, 79, 95, 134, 160, 170, 199]),
    ((5412352,14676479),3,0,273,62,[3, 7, 13],[4, 40, 53, 82, 95, 131, 173, 235, 277]),
    ((10780000,102735359),2,0,1365,175,[3, 5, 7, 13],[8, 73, 80, 190, 353, 463, 470, 535, 710, 743, 808, 925, 983, 1100, 1165, 1198, 1373]),
    ((30012928,440294399),3,0,1365,146,[3, 5, 7, 13],[4, 40, 95, 235, 355, 404, 550, 599, 719, 859, 914, 950, 1054, 1145, 1174, 1265, 1369]),
    ((380357208,2905943039),1,1,1365,189,[3, 5, 7, 11, 13],[5, 11, 200, 271, 460, 466, 551, 635, 655, 746, 830, 1006, 1090, 1181, 1201, 1285, 1370]),
    ((2061452800,9084176639),2,2,105,20,[3, 5, 7, 11, 11],[5, 25, 40, 53, 68, 88, 95, 103, 110]),
    ((8771862528,34317803519),9,0,195,39,[3, 5, 13],[25, 35, 61, 100, 116, 155, 181, 191, 220]),
    ((25912972800,240224624639),4,1,1365,195,[3, 5, 7, 11, 13],[25, 172, 250, 445, 467, 662, 740, 887, 922, 935, 1082, 1117, 1160, 1195, 1342, 1355, 1390]),
    ((122932953088,1921796997119),9,0,1365,146,[3, 5, 7, 13],[25, 61, 116, 256, 376, 425, 571, 620, 740, 880, 935, 971, 1075, 1166, 1195, 1286, 1390]),
    ((1557943123968,15808330137599),7,1,1365,189,[3, 5, 7, 11, 13],[145, 229, 320, 340, 424, 509, 515, 704, 775, 964, 970, 1055, 1139, 1159, 1250, 1334, 1510]),
    ((7924224563200,27047774650367),5,2,1365,155,[3, 5, 7, 11, 11, 13],[61, 166, 256, 361, 425, 530, 620, 725, 880, 971, 985, 1075, 1076, 1166, 1180, 1271, 1426])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_421 (n : ℕ) (hr : n%1365=421) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 421 n (by decide) hr large [
    ((1612173,2419199),3,0,105,20,[3, 5, 7],[11, 26, 46, 53, 61, 68, 88, 103, 116]),
    ((2366848,3424511),2,0,273,82,[3, 7, 13],[29, 59, 85, 94, 176, 185, 211, 241, 302]),
    ((2914912,22014719),1,0,1365,182,[3, 5, 7, 13],[79, 97, 149, 209, 352, 422, 482, 604, 664, 734, 877, 937, 989, 1007, 1189, 1262, 1444]),
    ((18783072,74511359),2,1,105,21,[3, 5, 7, 11],[2, 16, 37, 41, 62, 76, 86, 97, 107]),
    ((45619200,132088319),5,0,195,45,[3, 5, 13],[2, 22, 67, 74, 119, 139, 152, 184, 197]),
    ((75784192,440294399),3,0,1365,232,[3, 5, 7, 13],[88, 151, 166, 361, 593, 788, 803, 866, 998, 1048, 1061, 1076, 1243, 1258, 1271, 1321, 1453]),
    ((404890200,2905943039),1,1,1365,195,[3, 5, 7, 11, 13],[19, 32, 179, 214, 257, 292, 439, 452, 487, 634, 712, 907, 929, 1124, 1202, 1349, 1384]),
    ((1920827392,29822607359),6,0,1365,146,[3, 5, 7, 13],[11, 131, 271, 326, 362, 466, 557, 586, 677, 781, 817, 872, 1012, 1132, 1181, 1327, 1376]),
    ((24342861312,240224624639),4,1,1365,189,[3, 5, 7, 11, 13],[4, 89, 173, 193, 284, 368, 544, 628, 719, 739, 823, 908, 914, 1103, 1174, 1363, 1369]),
    ((123816008800,1653320148479),2,2,1365,155,[3, 5, 7, 11, 11, 13],[82, 187, 277, 382, 446, 551, 641, 746, 901, 992, 1006, 1096, 1097, 1187, 1201, 1292, 1447]),
    ((463826880000,7085657779199),3,2,1365,150,[3, 5, 7, 11, 11, 13],[41, 191, 223, 373, 496, 503, 548, 646, 776, 821, 958, 1003, 1133, 1231, 1276, 1283, 1406]),
    ((4400047314432,27047774650367),1,3,1365,168,[3, 5, 7, 11, 11, 11, 13],[34, 139, 307, 359, 412, 464, 632, 737, 814, 919, 944, 1049, 1087, 1192, 1217, 1322, 1399])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_505 (n : ℕ) (hr : n%1365=505) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 505 n (by decide) hr large [
    ((1612173,1834559),2,0,195,53,[3, 5, 13],[25, 38, 50, 103, 115, 128, 155, 193, 220]),
    ((1627648,2419199),3,0,105,34,[3, 5, 7],[4, 5, 19, 25, 40, 74, 89, 95, 109]),
    ((2196832,3424511),2,0,273,79,[3, 7, 13],[38, 50, 64, 115, 155, 206, 220, 232, 311]),
    ((2979328,7862399),3,0,195,46,[3, 5, 13],[19, 25, 64, 110, 149, 155, 175, 194, 214]),
    ((3880800,22014719),1,0,1365,210,[3, 5, 7, 13],[76, 100, 191, 230, 310, 401, 440, 646, 685, 776, 856, 895, 986, 1010, 1220, 1231, 1441]),
    ((9934848,102735359),2,0,1365,168,[3, 5, 7, 13],[38, 50, 115, 155, 220, 323, 388, 428, 493, 505, 610, 778, 883, 1025, 1130, 1298, 1403]),
    ((50295168,440294399),3,0,1365,189,[3, 5, 7, 13],[19, 25, 110, 194, 214, 305, 389, 565, 649, 740, 760, 844, 929, 935, 1124, 1195, 1384]),
    ((255818200,2905943039),1,1,1365,155,[3, 5, 7, 11, 13],[40, 131, 145, 235, 236, 326, 340, 431, 586, 691, 781, 886, 950, 1055, 1145, 1250, 1405]),
    ((958320000,13561067519),2,1,1365,150,[3, 5, 7, 11, 13],[20, 118, 163, 170, 293, 443, 475, 625, 748, 755, 800, 898, 1028, 1073, 1210, 1255, 1385]),
    ((9091006848,38932185599),3,2,105,21,[3, 5, 7, 11, 11],[20, 34, 44, 55, 65, 79, 100, 104, 125]),
    ((22573078528,240224624639),4,1,1365,182,[3, 5, 7, 11, 13],[5, 187, 200, 257, 382, 452, 460, 530, 655, 712, 725, 907, 985, 1097, 1180, 1292, 1370]),
    ((206009008128,1921796997119),9,0,1365,189,[3, 5, 7, 13],[40, 46, 131, 215, 235, 326, 410, 586, 670, 761, 781, 865, 950, 956, 1145, 1216, 1405]),
    ((1047831347200,15808330137599),7,1,1365,155,[3, 5, 7, 11, 13],[25, 89, 194, 284, 389, 544, 635, 649, 739, 740, 830, 844, 935, 1090, 1195, 1285, 1390]),
    ((14034980044800,27047774650367),12,0,1365,195,[3, 5, 7, 13],[5, 152, 187, 200, 347, 382, 425, 460, 607, 620, 655, 802, 880, 1075, 1097, 1292, 1370])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_511 (n : ℕ) (hr : n%1365=511) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 511 n (by decide) hr large [
    ((1612173,2419199),3,0,105,28,[3, 5, 7],[16, 23, 28, 56, 58, 86, 91, 98, 121]),
    ((1724800,7862399),3,0,195,35,[3, 5, 13],[11, 46, 76, 98, 128, 163, 176, 193, 206]),
    ((3346200,22014719),1,0,1365,195,[3, 5, 7, 13],[119, 197, 239, 379, 392, 434, 512, 574, 652, 694, 707, 847, 889, 967, 1162, 1289, 1484]),
    ((19274112,102735359),2,0,1365,234,[3, 5, 7, 13],[196, 217, 256, 287, 326, 347, 581, 742, 781, 802, 872, 1036, 1106, 1127, 1166, 1327, 1561]),
    ((60915712,440294399),3,0,1365,208,[3, 5, 7, 13],[98, 128, 163, 371, 401, 436, 518, 553, 583, 791, 826, 856, 973, 1073, 1246, 1346, 1463]),
    ((214156800,1819883519),4,0,1365,195,[3, 5, 7, 13],[49, 64, 218, 259, 413, 428, 623, 673, 764, 868, 883, 959, 974, 1078, 1169, 1219, 1414]),
    ((1216470112,13561067519),2,1,1365,169,[3, 5, 7, 11, 13],[71, 106, 197, 266, 301, 392, 526, 617, 652, 721, 812, 847, 1016, 1072, 1211, 1267, 1436]),
    ((5643269632,58118860799),3,1,1365,182,[3, 5, 7, 11, 13],[53, 133, 196, 263, 326, 406, 508, 536, 718, 781, 833, 991, 1043, 1106, 1288, 1316, 1418]),
    ((40821919072,354282888959),1,2,1365,178,[3, 5, 7, 11, 11, 13],[7, 137, 154, 284, 319, 427, 557, 592, 644, 739, 917, 1012, 1064, 1099, 1229, 1337, 1372]),
    ((249510756352,1921796997119),9,0,1365,208,[3, 5, 7, 13],[2, 119, 149, 184, 392, 422, 457, 539, 574, 604, 812, 847, 877, 994, 1094, 1267, 1367]),
    ((1855307520000,9919920890879),5,2,455,75,[5, 7, 11, 11, 13],[37, 112, 154, 177, 219, 294, 359, 427, 492]),
    ((4982661578752,27047774650367),8,1,1365,169,[3, 5, 7, 11, 13],[98, 154, 323, 358, 449, 518, 553, 644, 778, 869, 904, 973, 1064, 1099, 1268, 1324, 1463])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_535 (n : ℕ) (hr : n%1365=535) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 535 n (by decide) hr large [
    ((1612173,3424511),2,0,273,63,[3, 7, 13],[19, 82, 97, 110, 160, 173, 188, 251, 292]),
    ((2141568,7862399),3,0,195,39,[3, 5, 13],[29, 55, 80, 94, 119, 145, 184, 185, 224]),
    ((4695768,15966719),1,1,105,21,[3, 5, 7, 11],[10, 20, 31, 41, 55, 76, 80, 101, 115]),
    ((11404800,32497919),4,0,195,45,[3, 5, 13],[40, 47, 92, 112, 125, 157, 170, 190, 235]),
    ((18946048,102735359),2,0,1365,232,[3, 5, 7, 13],[110, 160, 173, 188, 355, 370, 383, 433, 565, 628, 643, 838, 1070, 1265, 1280, 1343, 1475]),
    ((86597632,246564863),5,0,273,62,[3, 7, 13],[20, 82, 124, 160, 173, 202, 215, 251, 293]),
    ((172480000,1819883519),4,0,1365,175,[3, 5, 7, 13],[40, 47, 157, 320, 430, 437, 502, 677, 710, 775, 892, 950, 1067, 1132, 1165, 1340, 1405]),
    ((1202116608,13561067519),2,1,1365,168,[3, 5, 7, 11, 13],[10, 115, 283, 388, 530, 635, 803, 908, 920, 985, 1025, 1090, 1193, 1258, 1298, 1363, 1375]),
    ((13356851200,70296145919),6,1,195,35,[3, 5, 11, 13],[8, 25, 38, 73, 103, 125, 155, 190, 203]),
    ((30954002200,354282888959),1,2,1365,155,[3, 5, 7, 11, 11, 13],[41, 55, 145, 146, 236, 250, 341, 496, 601, 691, 796, 860, 965, 1055, 1160, 1315, 1406]),
    ((115956720000,1653320148479),2,2,1365,150,[3, 5, 7, 11, 11, 13],[73, 118, 125, 248, 398, 430, 580, 703, 710, 755, 853, 983, 1028, 1165, 1210, 1340, 1438]),
    ((706478080000,7690945167359),10,0,1365,175,[3, 5, 7, 13],[5, 38, 103, 220, 278, 395, 460, 493, 668, 733, 740, 850, 1013, 1123, 1130, 1195, 1370]),
    ((4923869626368,27047774650367),8,1,1365,168,[3, 5, 7, 11, 13],[80, 145, 185, 250, 262, 367, 535, 640, 782, 887, 1055, 1160, 1172, 1237, 1277, 1342, 1445])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_595 (n : ℕ) (hr : n%1365=595) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 595 n (by decide) hr large [
    ((1612173,3424511),2,0,273,59,[3, 7, 13],[28, 67, 112, 119, 151, 158, 203, 242, 301]),
    ((2114200,22014719),1,0,1365,155,[3, 5, 7, 13],[56, 211, 316, 406, 511, 575, 680, 770, 875, 1030, 1121, 1135, 1225, 1226, 1316, 1330, 1421]),
    ((7920000,102735359),2,0,1365,150,[3, 5, 7, 13],[28, 158, 203, 340, 385, 515, 613, 658, 665, 788, 938, 970, 1120, 1243, 1250, 1295, 1393]),
    ((75132288,319334399),3,1,105,21,[3, 5, 7, 11],[4, 14, 25, 35, 49, 70, 74, 95, 109]),
    ((186554368,1819883519),4,0,1365,182,[3, 5, 7, 13],[7, 85, 197, 280, 392, 470, 652, 665, 722, 847, 917, 925, 995, 1120, 1177, 1190, 1372]),
    ((1619560800,13561067519),2,1,1365,195,[3, 5, 7, 11, 13],[35, 113, 155, 295, 308, 350, 428, 490, 568, 610, 623, 763, 805, 883, 1078, 1205, 1400]),
    ((8659763200,119760076799),7,0,1365,155,[3, 5, 7, 13],[35, 49, 140, 295, 400, 490, 595, 659, 764, 854, 959, 1114, 1205, 1219, 1309, 1310, 1400]),
    ((103651891200,976396861439),5,1,1365,195,[3, 5, 7, 11, 13],[71, 175, 190, 266, 281, 385, 476, 526, 721, 736, 890, 931, 1085, 1100, 1295, 1345, 1436]),
    ((764126691328,7690945167359),10,0,1365,182,[3, 5, 7, 13],[50, 175, 245, 253, 323, 448, 505, 518, 700, 778, 890, 973, 1085, 1163, 1345, 1358, 1415]),
    ((6633721036800,27047774650367),8,1,1365,195,[3, 5, 7, 11, 13],[92, 287, 365, 407, 547, 560, 602, 680, 742, 820, 862, 875, 1015, 1057, 1135, 1330, 1457])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_616 (n : ℕ) (hr : n%1365=616) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 616 n (by decide) hr large [
    ((1612173,3424511),2,0,273,52,[3, 7, 13],[7, 46, 98, 133, 137, 172, 224, 263, 280]),
    ((2914912,22014719),1,0,1365,182,[3, 5, 7, 13],[14, 92, 274, 287, 344, 469, 539, 547, 617, 742, 799, 812, 994, 1072, 1184, 1267, 1379]),
    ((19274112,102735359),2,0,1365,234,[3, 5, 7, 13],[7, 46, 137, 172, 371, 406, 497, 536, 592, 826, 917, 952, 956, 991, 1082, 1316, 1372]),
    ((62092800,440294399),3,0,1365,210,[3, 5, 7, 13],[23, 86, 203, 268, 296, 413, 476, 478, 541, 658, 686, 751, 868, 931, 1141, 1178, 1388]),
    ((135308800,1819883519),4,0,1365,155,[3, 5, 7, 13],[43, 134, 148, 238, 239, 329, 343, 434, 589, 694, 784, 889, 953, 1058, 1148, 1253, 1408]),
    ((1619560800,13561067519),2,1,1365,195,[3, 5, 7, 11, 13],[161, 211, 302, 406, 421, 497, 512, 616, 707, 757, 952, 967, 1121, 1162, 1316, 1331, 1526]),
    ((11939479552,119760076799),7,0,1365,182,[3, 5, 7, 13],[98, 176, 358, 371, 428, 553, 623, 631, 701, 826, 883, 896, 1078, 1156, 1268, 1351, 1463]),
    ((103651891200,976396861439),5,1,1365,195,[3, 5, 7, 11, 13],[64, 77, 119, 197, 259, 337, 379, 392, 532, 574, 652, 847, 974, 1169, 1247, 1289, 1429]),
    ((554224844800,7690945167359),10,0,1365,155,[3, 5, 7, 13],[22, 112, 217, 281, 386, 476, 581, 736, 827, 841, 931, 932, 1022, 1036, 1127, 1282, 1387]),
    ((6633721036800,27047774650367),8,1,1365,195,[3, 5, 7, 11, 13],[8, 49, 203, 218, 413, 463, 554, 658, 673, 749, 764, 868, 959, 1009, 1204, 1219, 1373])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_700 (n : ℕ) (hr : n%1365=700) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 700 n (by decide) hr large [
    ((1612173,3424511),2,0,273,52,[3, 7, 13],[11, 25, 77, 116, 154, 193, 245, 259, 284]),
    ((3346200,22014719),1,0,1365,195,[3, 5, 7, 13],[35, 50, 245, 295, 386, 490, 505, 581, 596, 700, 791, 841, 1036, 1051, 1205, 1246, 1400]),
    ((9934848,102735359),2,0,1365,168,[3, 5, 7, 13],[25, 193, 245, 298, 350, 518, 623, 700, 805, 830, 935, 973, 1078, 1103, 1208, 1285, 1390]),
    ((50295168,440294399),3,0,1365,189,[3, 5, 7, 13],[149, 175, 259, 350, 415, 539, 604, 695, 779, 805, 994, 1085, 1150, 1169, 1234, 1325, 1514]),
    ((214156800,1819883519),4,0,1365,195,[3, 5, 7, 13],[175, 302, 497, 575, 617, 757, 770, 812, 890, 952, 1030, 1072, 1085, 1225, 1267, 1345, 1540]),
    ((1505371648,13561067519),2,1,1365,188,[3, 5, 7, 11, 13],[85, 98, 280, 358, 365, 553, 560, 638, 820, 833, 995, 1015, 1093, 1190, 1268, 1288, 1450]),
    ((5830844800,58118860799),3,1,1365,185,[3, 5, 7, 11, 13],[49, 140, 179, 280, 319, 410, 595, 634, 644, 725, 865, 959, 1099, 1180, 1190, 1229, 1414]),
    ((40693137408,479979601919),8,0,1365,168,[3, 5, 7, 13],[67, 235, 287, 340, 392, 560, 665, 742, 847, 872, 977, 1015, 1120, 1145, 1250, 1327, 1432]),
    ((361169256448,3936584171519),6,1,1365,182,[3, 5, 7, 11, 13],[35, 193, 245, 308, 490, 518, 620, 700, 763, 830, 893, 973, 1075, 1103, 1285, 1348, 1400]),
    ((3323108296288,27047774650367),1,3,1365,146,[3, 5, 7, 11, 11, 11, 13],[85, 140, 176, 280, 371, 400, 491, 595, 631, 686, 826, 946, 995, 1141, 1190, 1310, 1450])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_715 (n : ℕ) (hr : n%1365=715) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 715 n (by decide) hr large [
    ((1612173,3424511),2,0,273,49,[3, 7, 13],[10, 52, 101, 127, 143, 169, 218, 260, 283]),
    ((1980000,8561279),2,0,455,75,[5, 7, 13],[10, 78, 143, 218, 260, 283, 325, 400, 465]),
    ((6899200,32497919),4,0,195,35,[3, 5, 13],[22, 35, 52, 65, 100, 130, 152, 182, 217]),
    ((14792800,102735359),2,0,1365,205,[3, 5, 7, 13],[10, 143, 218, 260, 283, 325, 400, 533, 598, 673, 715, 920, 988, 1193, 1235, 1310, 1375]),
    ((80426368,440294399),3,0,1365,239,[3, 5, 7, 13],[5, 109, 130, 200, 299, 460, 494, 655, 754, 824, 845, 949, 1019, 1040, 1279, 1300, 1370]),
    ((226972768,2905943039),1,1,1365,146,[3, 5, 7, 11, 13],[26, 130, 221, 250, 341, 445, 481, 536, 676, 796, 845, 991, 1040, 1160, 1300, 1355, 1391]),
    ((1410817408,13561067519),2,1,1365,182,[3, 5, 7, 11, 13],[13, 65, 125, 268, 338, 398, 520, 580, 650, 793, 853, 905, 923, 1105, 1178, 1360, 1378]),
    ((8110080000,39998300159),8,0,455,75,[5, 7, 13],[52, 120, 185, 260, 302, 325, 367, 442, 507]),
    ((36679548928,240224624639),4,1,1365,232,[3, 5, 7, 11, 13],[67, 130, 145, 340, 572, 767, 782, 845, 977, 1027, 1040, 1055, 1222, 1237, 1250, 1300, 1432]),
    ((195966856800,1653320148479),2,2,1365,195,[3, 5, 7, 11, 11, 13],[130, 208, 403, 425, 620, 698, 845, 880, 893, 1040, 1075, 1118, 1153, 1300, 1313, 1348, 1495]),
    ((929680457728,15808330137599),7,1,1365,146,[3, 5, 7, 11, 13],[130, 179, 299, 439, 494, 530, 634, 725, 754, 845, 949, 985, 1040, 1180, 1300, 1349, 1495]),
    ((11781944875008,27047774650367),5,2,1365,189,[3, 5, 7, 11, 11, 13],[26, 110, 130, 221, 305, 481, 565, 656, 676, 760, 845, 851, 1040, 1111, 1300, 1306, 1391])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_910 (n : ℕ) (hr : n%1365=910) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 910 n (by decide) hr large [
    ((1612173,2419199),3,0,105,21,[3, 5, 7],[14, 35, 44, 49, 65, 70, 79, 100, 119]),
    ((2252800,9999359),4,0,105,20,[3, 5, 7],[7, 22, 35, 50, 70, 77, 85, 92, 112]),
    ((9934848,40642559),5,0,105,21,[3, 5, 7],[11, 25, 35, 46, 56, 70, 91, 95, 116]),
    ((24347488,102735359),2,0,1365,263,[3, 5, 7, 13],[88, 130, 140, 403, 413, 455, 595, 725, 728, 868, 910, 998, 1040, 1180, 1183, 1313, 1453]),
    ((75132288,319334399),3,1,105,21,[3, 5, 7, 11],[4, 14, 25, 35, 49, 70, 74, 95, 109]),
    ((214156800,1819883519),4,0,1365,195,[3, 5, 7, 13],[22, 35, 182, 217, 260, 295, 442, 455, 490, 637, 715, 910, 932, 1127, 1205, 1352, 1387]),
    ((1410817408,13561067519),2,1,1365,182,[3, 5, 7, 11, 13],[8, 190, 203, 260, 385, 455, 463, 533, 658, 715, 728, 910, 988, 1100, 1183, 1295, 1373]),
    ((12875563008,119760076799),7,0,1365,189,[3, 5, 7, 13],[169, 175, 260, 344, 364, 455, 539, 715, 799, 890, 910, 994, 1079, 1085, 1274, 1345, 1534]),
    ((65489459200,976396861439),5,1,1365,155,[3, 5, 7, 11, 13],[1, 91, 196, 260, 365, 455, 560, 715, 806, 820, 910, 911, 1001, 1015, 1106, 1261, 1366]),
    ((877186252800,7690945167359),10,0,1365,195,[3, 5, 7, 13],[43, 238, 260, 455, 533, 680, 715, 728, 875, 910, 953, 988, 1135, 1148, 1183, 1330, 1408]),
    ((5778708103168,27047774650367),8,1,1365,182,[3, 5, 7, 11, 13],[70, 182, 260, 442, 455, 512, 637, 707, 715, 785, 910, 967, 980, 1162, 1240, 1352, 1435])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_925 (n : ℕ) (hr : n%1365=925) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 925 n (by decide) hr large [
    ((1612173,3424511),2,0,273,63,[3, 7, 13],[17, 43, 71, 134, 136, 199, 227, 253, 290]),
    ((2141568,7862399),3,0,195,39,[3, 5, 13],[29, 55, 80, 94, 119, 145, 184, 185, 224]),
    ((4818528,22014719),1,0,1365,234,[3, 5, 7, 13],[86, 125, 181, 415, 506, 541, 545, 580, 671, 905, 961, 1000, 1091, 1126, 1325, 1360, 1451]),
    ((15523200,102735359),2,0,1365,210,[3, 5, 7, 13],[43, 253, 290, 500, 563, 680, 745, 773, 890, 953, 955, 1018, 1135, 1163, 1228, 1345, 1408]),
    ((33827200,440294399),3,0,1365,155,[3, 5, 7, 13],[145, 250, 340, 445, 509, 614, 704, 809, 964, 1055, 1069, 1159, 1160, 1250, 1264, 1355, 1510]),
    ((404890200,2905943039),1,1,1365,195,[3, 5, 7, 11, 13],[46, 61, 215, 256, 410, 425, 620, 670, 761, 865, 880, 956, 971, 1075, 1166, 1216, 1411]),
    ((1202116608,13561067519),2,1,1365,168,[3, 5, 7, 11, 13],[23, 128, 205, 310, 335, 440, 478, 583, 608, 713, 790, 895, 1063, 1115, 1168, 1220, 1388]),
    ((13356851200,70296145919),6,1,195,35,[3, 5, 11, 13],[8, 25, 38, 73, 103, 125, 155, 190, 203]),
    ((63583027200,479979601919),8,0,1365,210,[3, 5, 7, 13],[22, 85, 295, 332, 542, 605, 722, 787, 815, 932, 995, 997, 1060, 1177, 1205, 1270, 1387]),
    ((471731273728,3936584171519),6,1,1365,208,[3, 5, 7, 11, 13],[8, 38, 73, 155, 190, 220, 428, 463, 493, 610, 710, 883, 983, 1100, 1130, 1165, 1373]),
    ((3507690780000,16682373227519),2,3,455,75,[5, 7, 11, 11, 11, 13],[45, 113, 178, 253, 295, 318, 360, 435, 500]),
    ((12226027061248,27047774650367),12,0,1365,182,[3, 5, 7, 13],[172, 250, 362, 445, 557, 635, 817, 830, 887, 1012, 1082, 1090, 1160, 1285, 1342, 1355, 1537])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_946 (n : ℕ) (hr : n%1365=946) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 946 n (by decide) hr large [
    ((1612173,3424511),2,0,273,65,[3, 7, 13],[8, 73, 80, 106, 164, 190, 197, 262, 281]),
    ((2483712,22014719),1,0,1365,168,[3, 5, 7, 13],[107, 212, 289, 394, 419, 524, 562, 667, 692, 797, 874, 979, 1147, 1199, 1252, 1304, 1472]),
    ((12573792,102735359),2,0,1365,189,[3, 5, 7, 13],[106, 197, 262, 281, 346, 437, 626, 652, 736, 827, 892, 1016, 1081, 1172, 1256, 1282, 1471]),
    ((53539200,440294399),3,0,1365,195,[3, 5, 7, 13],[53, 131, 173, 313, 326, 368, 446, 508, 586, 628, 641, 781, 823, 901, 1096, 1223, 1418]),
    ((376342912,2905943039),1,1,1365,188,[3, 5, 7, 11, 13],[89, 109, 187, 284, 362, 382, 544, 557, 739, 817, 824, 1012, 1019, 1097, 1279, 1292, 1454]),
    ((1457711200,13561067519),2,1,1365,185,[3, 5, 7, 11, 13],[142, 181, 191, 272, 412, 506, 646, 727, 737, 776, 961, 1052, 1091, 1192, 1231, 1322, 1507]),
    ((10173284352,119760076799),7,0,1365,168,[3, 5, 7, 13],[23, 191, 296, 373, 478, 503, 608, 646, 751, 776, 881, 958, 1063, 1231, 1283, 1336, 1388]),
    ((90292314112,976396861439),5,1,1365,182,[3, 5, 7, 11, 13],[34, 97, 149, 307, 359, 422, 604, 632, 734, 814, 877, 944, 1007, 1087, 1189, 1217, 1399]),
    ((653150705152,7085657779199),3,2,1365,178,[3, 5, 7, 11, 11, 13],[23, 118, 296, 391, 443, 478, 608, 716, 751, 881, 898, 1028, 1063, 1171, 1301, 1336, 1388]),
    ((5970785075200,27047774650367),8,1,1365,185,[3, 5, 7, 11, 13],[79, 118, 209, 394, 433, 443, 524, 664, 758, 898, 979, 989, 1028, 1213, 1304, 1343, 1444])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_1015 (n : ℕ) (hr : n%1365=1015) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 1015 n (by decide) hr large [
    ((1612173,2419199),3,0,105,21,[3, 5, 7],[14, 35, 44, 49, 65, 70, 79, 100, 119]),
    ((2252800,9999359),4,0,105,20,[3, 5, 7],[7, 22, 35, 50, 70, 77, 85, 92, 112]),
    ((9934848,40642559),5,0,105,21,[3, 5, 7],[11, 25, 35, 46, 56, 70, 91, 95, 116]),
    ((26234208,102735359),2,0,1365,273,[3, 5, 7, 13],[70, 200, 343, 473, 655, 928, 980, 1253, 1435]),
    ((75132288,319334399),3,1,105,21,[3, 5, 7, 11],[4, 14, 25, 35, 49, 70, 74, 95, 109]),
    ((186554368,440294399),3,0,1365,364,[3, 5, 7, 13],[35, 100, 464, 490, 854, 919, 1010, 1309, 1400]),
    ((416677888,658022399),7,0,105,34,[3, 5, 7],[14, 29, 35, 49, 50, 64, 70, 85, 119]),
    ((568187928,1946609279),1,2,105,21,[3, 5, 7, 11, 11],[11, 25, 35, 46, 56, 70, 91, 95, 116]),
    ((1410817408,2905943039),1,1,1365,364,[3, 5, 7, 11, 13],[86, 385, 476, 541, 905, 931, 1295, 1360, 1451]),
    ((2543321088,10559324159),9,0,105,21,[3, 5, 7],[16, 35, 56, 65, 70, 86, 91, 100, 121]),
    ((9227468800,42257940479),10,0,105,20,[3, 5, 7],[8, 28, 35, 43, 50, 70, 85, 98, 113]),
    ((40693137408,169073049599),11,0,105,21,[3, 5, 7],[4, 14, 25, 35, 49, 70, 74, 95, 109]),
    ((145456109568,654060718079),5,2,105,21,[3, 5, 7, 11, 11],[16, 35, 56, 65, 70, 86, 91, 100, 121]),
    ((527731916800,2637006704639),6,2,105,20,[3, 5, 7, 11, 11],[8, 28, 35, 43, 50, 70, 85, 98, 113]),
    ((2327297753088,10589554483199),7,2,105,21,[3, 5, 7, 11, 11],[4, 14, 25, 35, 49, 70, 74, 95, 109]),
    ((10417443176448,27047774650367),15,0,105,21,[3, 5, 7],[14, 35, 44, 49, 65, 70, 79, 100, 119])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_1051 (n : ℕ) (hr : n%1365=1051) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 1051 n (by decide) hr large [
    ((1612173,2419199),3,0,105,20,[3, 5, 7],[11, 26, 46, 53, 61, 68, 88, 103, 116]),
    ((2196832,3424511),2,0,273,79,[3, 7, 13],[38, 50, 64, 115, 155, 206, 220, 232, 311]),
    ((2914912,22014719),1,0,1365,182,[3, 5, 7, 13],[37, 139, 167, 349, 412, 464, 622, 674, 737, 919, 947, 1049, 1129, 1192, 1259, 1322, 1402]),
    ((18783072,74511359),2,1,105,21,[3, 5, 7, 11],[2, 16, 37, 41, 62, 76, 86, 97, 107]),
    ((49764352,440294399),3,0,1365,188,[3, 5, 7, 13],[103, 116, 298, 376, 383, 571, 578, 656, 838, 851, 1013, 1033, 1111, 1208, 1286, 1306, 1468]),
    ((409053568,1937295359),3,1,273,49,[3, 7, 11, 13],[10, 59, 85, 101, 127, 176, 218, 241, 283]),
    ((1618051072,7396945919),5,0,1365,268,[3, 5, 7, 13],[29, 94, 164, 302, 367, 437, 484, 554, 619, 757, 827, 892, 1004, 1009, 1277, 1282, 1394]),
    ((7159715200,58118860799),3,1,1365,205,[3, 5, 7, 11, 13],[101, 176, 218, 241, 283, 358, 491, 556, 631, 673, 878, 946, 1151, 1193, 1268, 1333, 1466]),
    ((39457495000,354282888959),1,2,1365,175,[3, 5, 7, 11, 11, 13],[64, 227, 337, 344, 409, 584, 617, 682, 799, 857, 974, 1039, 1072, 1247, 1312, 1319, 1429]),
    ((203834785792,1921796997119),9,0,1365,188,[3, 5, 7, 13],[124, 137, 319, 397, 404, 592, 599, 677, 859, 872, 1034, 1054, 1132, 1229, 1307, 1327, 1489]),
    ((1675483414528,8455906787327),9,1,273,49,[3, 7, 11, 13],[29, 71, 94, 136, 185, 211, 227, 253, 302]),
    ((6627537190912,27047774650367),11,0,1365,268,[3, 5, 7, 13],[31, 101, 148, 218, 283, 421, 491, 556, 668, 673, 941, 946, 1058, 1123, 1193, 1331, 1396])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_1120 (n : ℕ) (hr : n%1365=1120) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 1120 n (by decide) hr large [
    ((1612173,2419199),3,0,105,21,[3, 5, 7],[14, 35, 44, 49, 65, 70, 79, 100, 119]),
    ((2252800,9999359),4,0,105,20,[3, 5, 7],[7, 22, 35, 50, 70, 77, 85, 92, 112]),
    ((9934848,40642559),5,0,105,21,[3, 5, 7],[11, 25, 35, 46, 56, 70, 91, 95, 116]),
    ((34265088,132088319),5,0,195,39,[3, 5, 13],[20, 46, 56, 85, 95, 121, 160, 176, 215]),
    ((94450048,440294399),3,0,1365,259,[3, 5, 7, 13],[119, 184, 224, 275, 289, 380, 574, 665, 679, 730, 770, 835, 1094, 1120, 1199, 1225, 1484]),
    ((360498688,2905943039),1,1,1365,184,[3, 5, 7, 11, 13],[35, 100, 191, 280, 371, 436, 490, 581, 646, 800, 826, 1010, 1036, 1190, 1255, 1346, 1400]),
    ((2543321088,10559324159),9,0,105,21,[3, 5, 7],[16, 35, 56, 65, 70, 86, 91, 100, 121]),
    ((10294755328,119760076799),7,0,1365,169,[3, 5, 7, 13],[14, 70, 239, 274, 365, 434, 469, 560, 694, 785, 820, 889, 980, 1015, 1184, 1240, 1379]),
    ((47757918208,479979601919),8,0,1365,182,[3, 5, 7, 13],[7, 35, 137, 217, 280, 347, 410, 490, 592, 620, 802, 865, 917, 1075, 1127, 1190, 1372]),
    ((439419278848,7085657779199),3,2,1365,146,[3, 5, 7, 11, 11, 13],[85, 134, 280, 329, 449, 589, 644, 680, 784, 875, 904, 995, 1099, 1135, 1190, 1330, 1450]),
    ((5568809882328,27047774650367),1,3,1365,189,[3, 5, 7, 11, 11, 11, 13],[70, 155, 161, 350, 421, 610, 616, 701, 785, 805, 896, 980, 1156, 1240, 1331, 1351, 1435])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_1135 (n : ℕ) (hr : n%1365=1135) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 1135 n (by decide) hr large [
    ((1612173,1834559),2,0,195,52,[3, 5, 13],[35, 40, 53, 100, 113, 118, 170, 178, 230]),
    ((1724800,3424511),2,0,273,70,[3, 7, 13],[1, 22, 92, 113, 157, 178, 248, 269, 274]),
    ((3011800,22014719),1,0,1365,185,[3, 5, 7, 13],[41, 226, 265, 275, 356, 496, 590, 730, 811, 821, 860, 1045, 1136, 1175, 1276, 1315, 1406]),
    ((16195608,51891839),1,1,195,39,[3, 5, 11, 13],[25, 56, 95, 116, 121, 155, 160, 181, 220]),
    ((40213888,440294399),3,0,1365,169,[3, 5, 7, 13],[89, 124, 215, 284, 319, 410, 544, 635, 670, 739, 830, 865, 1034, 1090, 1229, 1285, 1454]),
    ((186554368,1819883519),4,0,1365,182,[3, 5, 7, 13],[62, 142, 205, 272, 335, 415, 517, 545, 727, 790, 842, 1000, 1052, 1115, 1297, 1325, 1427]),
    ((1349484928,13561067519),2,1,1365,178,[3, 5, 7, 11, 13],[58, 188, 223, 275, 370, 548, 643, 695, 730, 860, 968, 1003, 1133, 1150, 1280, 1315, 1423]),
    ((12336332800,119760076799),7,0,1365,185,[3, 5, 7, 13],[34, 125, 310, 349, 359, 440, 580, 674, 814, 895, 905, 944, 1129, 1220, 1259, 1360, 1399]),
    ((103555268608,479979601919),8,0,1365,268,[3, 5, 7, 13],[17, 155, 220, 290, 337, 407, 472, 610, 680, 745, 857, 862, 1130, 1135, 1247, 1312, 1382]),
    ((458221772800,3936584171519),6,1,1365,205,[3, 5, 7, 11, 13],[80, 148, 353, 395, 470, 535, 668, 743, 785, 808, 850, 925, 1058, 1123, 1198, 1240, 1445]),
    ((2525279680000,27047774650367),4,2,1365,175,[3, 5, 7, 11, 11, 13],[22, 185, 295, 302, 367, 542, 575, 640, 757, 815, 932, 997, 1030, 1205, 1270, 1277, 1387])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_1141 (n : ℕ) (hr : n%1365=1141) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 1141 n (by decide) hr large [
    ((1612173,3424511),2,0,273,59,[3, 7, 13],[28, 67, 112, 119, 151, 158, 203, 242, 301]),
    ((3380608,14676479),3,0,273,49,[3, 7, 13],[14, 56, 79, 121, 170, 196, 212, 238, 287]),
    ((7920000,36691199),3,0,455,75,[5, 7, 13],[56, 121, 196, 238, 261, 303, 378, 443, 511]),
    ((27596800,132088319),5,0,195,35,[3, 5, 13],[14, 49, 62, 79, 92, 127, 157, 179, 209]),
    ((59171200,440294399),3,0,1365,205,[3, 5, 7, 13],[56, 121, 196, 238, 443, 511, 716, 758, 833, 898, 1031, 1106, 1148, 1171, 1213, 1288, 1421]),
    ((326095000,2905943039),1,1,1365,175,[3, 5, 7, 11, 13],[37, 44, 154, 317, 427, 434, 499, 674, 707, 772, 889, 947, 1064, 1129, 1162, 1337, 1402]),
    ((907891072,13561067519),2,1,1365,146,[3, 5, 7, 11, 13],[22, 77, 217, 337, 386, 532, 581, 701, 841, 896, 932, 1036, 1127, 1156, 1247, 1351, 1387]),
    ((5643269632,58118860799),3,1,1365,182,[3, 5, 7, 11, 13],[11, 193, 266, 448, 466, 518, 578, 721, 791, 851, 973, 1033, 1103, 1246, 1306, 1358, 1376]),
    ((36364027392,160919700479),4,2,105,21,[3, 5, 7, 11, 11],[4, 14, 28, 49, 53, 74, 88, 98, 109]),
    ((146718195712,976396861439),5,1,1365,232,[3, 5, 7, 11, 13],[112, 344, 539, 554, 617, 749, 799, 812, 827, 994, 1009, 1022, 1072, 1204, 1267, 1282, 1477]),
    ((783867427200,7085657779199),3,2,1365,195,[3, 5, 7, 11, 11, 13],[1, 196, 218, 413, 491, 638, 673, 686, 833, 868, 911, 946, 1093, 1106, 1141, 1288, 1366]),
    ((3718721830912,27047774650367),8,1,1365,146,[3, 5, 7, 11, 13],[14, 43, 134, 238, 274, 329, 469, 589, 638, 784, 833, 953, 1093, 1148, 1184, 1288, 1379])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_1246 (n : ℕ) (hr : n%1365=1246) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 1246 n (by decide) hr large [
    ((1612173,3424511),2,0,273,52,[3, 7, 13],[11, 25, 77, 116, 154, 193, 245, 259, 284]),
    ((2851200,7862399),3,0,195,45,[3, 5, 13],[38, 58, 71, 103, 116, 136, 181, 188, 233]),
    ((4736512,22014719),1,0,1365,232,[3, 5, 7, 13],[22, 154, 217, 232, 427, 659, 854, 869, 932, 1064, 1114, 1127, 1142, 1309, 1324, 1337, 1387]),
    ((21649408,60662783),4,0,273,62,[3, 7, 13],[29, 71, 133, 175, 211, 224, 253, 266, 302]),
    ((43120000,440294399),3,0,1365,175,[3, 5, 7, 13],[58, 233, 266, 331, 448, 506, 623, 688, 721, 896, 961, 968, 1078, 1241, 1351, 1358, 1423]),
    ((300529152,2905943039),1,1,1365,168,[3, 5, 7, 11, 13],[2, 14, 79, 119, 184, 287, 352, 392, 457, 469, 574, 742, 847, 989, 1094, 1262, 1367]),
    ((1521428832,13561067519),2,1,1365,189,[3, 5, 7, 11, 13],[1, 7, 92, 176, 196, 287, 371, 547, 631, 722, 742, 826, 911, 917, 1106, 1177, 1366]),
    ((11784184192,58118860799),3,1,1365,263,[3, 5, 7, 11, 13],[46, 88, 98, 361, 371, 413, 553, 683, 686, 826, 868, 956, 998, 1138, 1141, 1271, 1411]),
    ((28989180000,354282888959),1,2,1365,150,[3, 5, 7, 11, 11, 13],[32, 77, 214, 259, 389, 487, 532, 539, 662, 812, 844, 994, 1117, 1124, 1169, 1267, 1397]),
    ((176619520000,1921796997119),9,0,1365,175,[3, 5, 7, 13],[7, 14, 79, 254, 287, 352, 469, 527, 644, 709, 742, 917, 982, 989, 1099, 1262, 1372]),
    ((1230967406592,15808330137599),7,1,1365,168,[3, 5, 7, 11, 13],[128, 233, 401, 506, 518, 583, 623, 688, 791, 856, 896, 961, 973, 1078, 1246, 1351, 1493]),
    ((14545610956800,27047774650367),5,2,1365,210,[3, 5, 7, 11, 11, 13],[2, 119, 184, 212, 329, 392, 394, 457, 574, 602, 667, 784, 847, 1057, 1094, 1304, 1367])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_1261 (n : ℕ) (hr : n%1365=1261) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 1261 n (by decide) hr large [
    ((1612173,3424511),2,0,273,49,[3, 7, 13],[10, 52, 101, 127, 143, 169, 218, 260, 283]),
    ((1980000,22014719),1,0,1365,150,[3, 5, 7, 13],[104, 202, 247, 254, 377, 527, 559, 709, 832, 839, 884, 982, 1112, 1157, 1294, 1339, 1469]),
    ((18783072,74511359),2,1,105,21,[3, 5, 7, 11],[2, 16, 37, 41, 62, 76, 86, 97, 107]),
    ((46638592,440294399),3,0,1365,182,[3, 5, 7, 13],[26, 208, 221, 278, 403, 473, 481, 551, 676, 733, 746, 928, 1006, 1118, 1201, 1313, 1391]),
    ((404890200,2905943039),1,1,1365,195,[3, 5, 7, 11, 13],[172, 299, 494, 572, 614, 754, 767, 809, 887, 949, 1027, 1069, 1082, 1222, 1264, 1342, 1537]),
    ((2164940800,29822607359),6,0,1365,155,[3, 5, 7, 13],[26, 116, 221, 376, 467, 481, 571, 572, 662, 676, 767, 922, 1027, 1117, 1222, 1286, 1391]),
    ((25912972800,240224624639),4,1,1365,195,[3, 5, 7, 11, 13],[158, 208, 299, 403, 418, 494, 509, 613, 704, 754, 949, 964, 1118, 1159, 1313, 1328, 1523]),
    ((191031672832,1921796997119),9,0,1365,182,[3, 5, 7, 13],[47, 229, 242, 299, 424, 494, 502, 572, 697, 754, 767, 949, 1027, 1139, 1222, 1334, 1412]),
    ((1658430259200,15808330137599),7,1,1365,195,[3, 5, 7, 11, 13],[26, 88, 166, 208, 221, 361, 403, 481, 676, 803, 998, 1076, 1118, 1258, 1271, 1313, 1391]),
    ((8867597516800,27047774650367),12,0,1365,155,[3, 5, 7, 13],[53, 208, 299, 313, 403, 404, 494, 508, 599, 754, 859, 949, 1054, 1118, 1223, 1313, 1418])]
  · decide +kernel
  · decide +kernel

private theorem band_1365_1330 (n : ℕ) (hr : n%1365=1330) (large : 1612172<n) : n ∉ S := by
  apply catalog 1365 1330 n (by decide) hr large [
    ((1612173,2419199),3,0,105,21,[3, 5, 7],[14, 35, 44, 49, 65, 70, 79, 100, 119]),
    ((1875808,22014719),1,0,1365,146,[3, 5, 7, 13],[70, 106, 161, 301, 421, 470, 616, 665, 785, 925, 980, 1016, 1120, 1211, 1240, 1331, 1435]),
    ((11659648,102735359),2,0,1365,182,[3, 5, 7, 13],[35, 53, 235, 308, 490, 508, 560, 620, 763, 833, 893, 1015, 1075, 1145, 1288, 1348, 1400]),
    ((75132288,319334399),3,1,105,21,[3, 5, 7, 11],[4, 14, 25, 35, 49, 70, 74, 95, 109]),
    ((303136768,1819883519),4,0,1365,232,[3, 5, 7, 13],[77, 127, 140, 155, 322, 337, 350, 400, 532, 595, 610, 805, 1037, 1232, 1247, 1310, 1442]),
    ((1619560800,13561067519),2,1,1365,195,[3, 5, 7, 11, 13],[28, 175, 253, 448, 470, 665, 743, 890, 925, 938, 1085, 1120, 1163, 1198, 1345, 1358, 1393]),
    ((7683309568,119760076799),7,0,1365,146,[3, 5, 7, 13],[50, 154, 190, 245, 385, 505, 554, 700, 749, 869, 1009, 1064, 1100, 1204, 1295, 1324, 1415]),
    ((97371445248,976396861439),5,1,1365,189,[3, 5, 7, 11, 13],[56, 140, 316, 400, 491, 511, 595, 680, 686, 875, 946, 1135, 1141, 1226, 1310, 1330, 1421]),
    ((495264035200,7085657779199),3,2,1365,155,[3, 5, 7, 11, 11, 13],[70, 175, 239, 344, 434, 539, 694, 785, 799, 889, 890, 980, 994, 1085, 1240, 1345, 1435]),
    ((6633721036800,27047774650367),8,1,1365,195,[3, 5, 7, 11, 13],[7, 50, 85, 232, 245, 280, 427, 505, 700, 722, 917, 995, 1142, 1177, 1190, 1337, 1372])]
  · decide +kernel
  · decide +kernel

theorem class_1365 (n : ℕ) (large : 1612172<n) (mem : n%1365 ∈ [1, 10, 70, 106, 115, 301, 316, 325, 400, 421, 505, 511, 535, 595, 616, 700, 715, 910, 925, 946, 1015, 1051, 1120, 1135, 1141, 1246, 1261, 1330]) : n ∉ S := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact band_1365_1 n h large
  · exact band_1365_10 n h large
  · exact band_1365_70 n h large
  · exact band_1365_106 n h large
  · exact band_1365_115 n h large
  · exact band_1365_301 n h large
  · exact band_1365_316 n h large
  · exact band_1365_325 n h large
  · exact band_1365_400 n h large
  · exact band_1365_421 n h large
  · exact band_1365_505 n h large
  · exact band_1365_511 n h large
  · exact band_1365_535 n h large
  · exact band_1365_595 n h large
  · exact band_1365_616 n h large
  · exact band_1365_700 n h large
  · exact band_1365_715 n h large
  · exact band_1365_910 n h large
  · exact band_1365_925 n h large
  · exact band_1365_946 n h large
  · exact band_1365_1015 n h large
  · exact band_1365_1051 n h large
  · exact band_1365_1120 n h large
  · exact band_1365_1135 n h large
  · exact band_1365_1141 n h large
  · exact band_1365_1246 n h large
  · exact band_1365_1261 n h large
  · exact band_1365_1330 n h large

private theorem band_4095_76 (n : ℕ) (hr : n%4095=76) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 76 n (by decide) hr large [
    ((1612173,3832919),1,0,585,117,[3, 3, 5, 13],[22, 139, 167, 284, 347, 427, 464, 544, 607]),
    ((2851200,7862399),3,0,195,45,[3, 5, 13],[38, 58, 71, 103, 116, 136, 181, 188, 233]),
    ((6040672,17886959),2,0,585,131,[3, 3, 5, 13],[11, 142, 232, 272, 362, 376, 466, 506, 596]),
    ((8566272,32497919),4,0,195,39,[3, 5, 13],[19, 29, 58, 68, 94, 133, 149, 188, 214]),
    ((29910232,51891839),1,1,195,53,[3, 5, 11, 13],[2, 14, 67, 79, 92, 119, 157, 184, 197]),
    ((43120000,102735359),2,0,1365,350,[3, 5, 7, 13],[37, 142, 401, 506, 856, 947, 961, 1052, 1402]),
    ((90124672,242161919),2,1,195,46,[3, 5, 11, 13],[1, 7, 46, 92, 131, 137, 157, 176, 196]),
    ((104936832,440294399),3,0,1365,273,[3, 5, 7, 13],[71, 253, 428, 526, 701, 883, 1156, 1163, 1436]),
    ((335306752,532546559),6,0,195,61,[3, 5, 13],[17, 47, 56, 82, 86, 112, 121, 151, 212]),
    ((493453312,695036159),7,0,117,37,[3, 3, 13],[4, 41, 67, 95, 121]),
    ((558835200,1819883519),4,0,1365,315,[3, 5, 7, 13],[214, 263, 578, 718, 809, 1033, 1124, 1264, 1579]),
    ((1678989312,7396945919),5,0,1365,273,[3, 5, 7, 13],[107, 289, 359, 562, 632, 814, 1087, 1199, 1472]),
    ((6900170200,28332944639),1,1,4095,805,[3, 3, 5, 7, 11, 13],[92, 547, 1289, 1744, 2549, 2927, 3004, 3382, 4187]),
    ((24742592512,83567877119),8,0,585,131,[3, 3, 5, 13],[79, 119, 209, 223, 313, 353, 443, 574, 664]),
    ((60443615232,290770421759),6,0,4095,819,[3, 3, 5, 7, 13],[316, 827, 1646, 1772, 2591, 2647, 3466, 3592, 4411]),
    ((280401149952,1167660748799),7,0,4095,882,[3, 3, 5, 7, 13],[158, 823, 886, 1733, 1796, 2461, 3343, 3371, 4253]),
    ((654485708800,3936584171519),6,1,1365,245,[3, 5, 7, 11, 13],[37, 191, 401, 646, 737, 856, 947, 1192, 1402]),
    ((3055588412800,15320546841599),3,3,195,35,[3, 5, 11, 11, 11, 13],[31, 61, 83, 113, 148, 161, 178, 191, 226]),
    ((13677415628800,27047774650367),11,1,195,35,[3, 5, 11, 13],[8, 43, 56, 73, 86, 121, 151, 173, 203])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_91 (n : ℕ) (hr : n%4095=91) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 91 n (by decide) hr large [
    ((1612173,2419199),3,0,105,28,[3, 5, 7],[16, 23, 28, 56, 58, 86, 91, 98, 121]),
    ((1927552,5503679),2,0,315,74,[3, 3, 5, 7],[46, 91, 116, 161, 172, 217, 242, 287, 361]),
    ((3110272,22014719),1,0,1365,188,[3, 5, 7, 13],[7, 169, 182, 364, 442, 449, 637, 644, 722, 904, 917, 1079, 1099, 1177, 1274, 1352, 1372]),
    ((18218200,214643519),1,0,4095,455,[3, 3, 5, 7, 13],[7, 169, 182, 637, 722, 1177, 1352, 1807, 2009, 2464, 2639, 3094, 3179, 3634, 3647, 3809, 4102]),
    ((160855552,1819883519),4,0,1365,169,[3, 5, 7, 13],[113, 169, 308, 364, 533, 568, 659, 728, 763, 854, 988, 1079, 1114, 1183, 1274, 1309, 1478]),
    ((746217472,7396945919),5,0,1365,182,[3, 5, 7, 13],[154, 182, 284, 364, 427, 494, 557, 637, 739, 767, 949, 1012, 1064, 1222, 1274, 1337, 1519]),
    ((5397939712,58118860799),3,1,1365,178,[3, 5, 7, 11, 13],[56, 91, 221, 238, 368, 403, 511, 641, 676, 728, 823, 1001, 1096, 1148, 1183, 1313, 1421]),
    ((37955264512,566658892799),3,1,4095,472,[3, 3, 5, 7, 11, 13],[56, 403, 511, 641, 1001, 1096, 1456, 1586, 2041, 2513, 2968, 3098, 3458, 3553, 3913, 4043, 4151]),
    ((445709811712,4679801118719),8,0,4095,556,[3, 3, 5, 7, 13],[224, 494, 728, 809, 1043, 1313, 1628, 1729, 2044, 2314, 2548, 2629, 2863, 3133, 3448, 4004, 4319]),
    ((3056506765312,27047774650367),11,0,1365,182,[3, 5, 7, 13],[28, 91, 158, 221, 301, 403, 431, 613, 676, 728, 886, 938, 1001, 1183, 1211, 1313, 1393])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_706 (n : ℕ) (hr : n%4095=706) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 706 n (by decide) hr large [
    ((1612173,1834559),2,0,195,39,[3, 5, 13],[1, 22, 61, 92, 131, 152, 157, 191, 196]),
    ((1724800,7862399),3,0,195,35,[3, 5, 13],[11, 46, 76, 98, 128, 163, 176, 193, 206]),
    ((5948800,17886959),2,0,585,130,[3, 3, 5, 13],[61, 92, 191, 196, 326, 412, 542, 547, 646]),
    ((17036800,23569919),4,1,15,5,[3, 5, 11],[4, 8, 13, 14, 19]),
    ((22353408,33388991),2,0,819,252,[3, 3, 7, 13],[79, 191, 443, 646, 898]),
    ((28792192,51891839),1,1,195,52,[3, 5, 11, 13],[4, 17, 64, 77, 82, 134, 142, 194, 199]),
    ((44611072,76658399),3,0,585,178,[3, 3, 5, 13],[46, 98, 163, 206, 271, 323, 388, 566, 631]),
    ((63281152,132088319),5,0,195,53,[3, 5, 13],[19, 32, 44, 97, 109, 122, 149, 187, 214]),
    ((104936832,440294399),3,0,1365,273,[3, 5, 7, 13],[176, 323, 358, 596, 631, 778, 1051, 1268, 1541]),
    ((338060800,1819883519),4,0,1365,245,[3, 5, 7, 13],[88, 179, 298, 389, 634, 844, 998, 1208, 1453]),
    ((1578299800,6326480159),1,2,195,35,[3, 5, 11, 11, 13],[7, 37, 59, 89, 124, 137, 154, 167, 202]),
    ((3777725952,17743864319),4,0,4095,819,[3, 3, 5, 7, 13],[634, 1453, 1544, 2209, 2363, 3028, 3119, 3938, 4729]),
    ((14598707200,72120222719),5,0,4095,805,[3, 3, 5, 7, 13],[317, 772, 1514, 1969, 2774, 3152, 3229, 3607, 4412]),
    ((61481254912,290770421759),6,0,4095,826,[3, 3, 5, 7, 13],[386, 757, 1387, 1576, 2206, 3032, 3662, 3851, 4481]),
    ((203157706752,976396861439),5,1,1365,273,[3, 5, 7, 11, 13],[4, 179, 277, 452, 634, 907, 914, 1187, 1369]),
    ((948479586912,3574794263039),2,3,195,39,[3, 5, 11, 11, 11, 13],[7, 46, 47, 86, 112, 137, 151, 176, 202]),
    ((3357466427392,18737520721919),9,0,4095,763,[3, 3, 5, 7, 13],[197, 379, 1072, 1709, 2017, 2654, 3347, 3529, 4292]),
    ((15473565499392,27047774650367),10,0,4095,819,[3, 3, 5, 7, 13],[536, 1327, 2146, 2237, 2902, 3056, 3721, 3812, 4631])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_745 (n : ℕ) (hr : n%4095=745) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 745 n (by decide) hr large [
    ((1612173,2419199),3,0,105,21,[3, 5, 7],[10, 20, 34, 55, 59, 80, 94, 104, 115]),
    ((2087008,2483711),2,1,21,7,[3, 7, 11],[5, 10, 17, 19, 26]),
    ((2424928,3424511),2,0,273,83,[3, 7, 13],[40, 61, 118, 131, 139, 152, 209, 230, 313]),
    ((2513368,3832919),1,0,585,169,[3, 3, 5, 13],[80, 145, 161, 226, 395, 431, 460, 496, 665]),
    ((3807232,14676479),3,0,273,52,[3, 7, 13],[20, 59, 76, 115, 167, 202, 206, 241, 293]),
    ((11659648,102735359),2,0,1365,182,[3, 5, 7, 13],[40, 118, 230, 313, 425, 503, 685, 698, 755, 880, 950, 958, 1028, 1153, 1210, 1223, 1405]),
    ((77096448,1001669759),2,0,4095,468,[3, 3, 5, 7, 13],[40, 230, 698, 950, 958, 1210, 1678, 1868, 2120, 2245, 2588, 2848, 3155, 3415, 3758, 3883, 4135]),
    ((541235200,7396945919),5,0,1365,155,[3, 5, 7, 13],[5, 110, 265, 356, 370, 460, 461, 551, 565, 656, 811, 916, 1006, 1111, 1175, 1280, 1370]),
    ((6478243200,58118860799),3,1,1365,195,[3, 5, 7, 11, 13],[40, 55, 209, 250, 404, 419, 614, 664, 755, 859, 874, 950, 965, 1069, 1160, 1210, 1405]),
    ((27944611200,566658892799),3,1,4095,405,[3, 3, 5, 7, 11, 13],[55, 404, 755, 874, 1160, 1405, 1574, 1979, 2224, 2330, 2575, 2980, 3149, 3394, 3680, 3799, 4150]),
    ((564326963200,9519869399039),5,1,4095,455,[3, 3, 5, 7, 11, 13],[101, 290, 556, 745, 920, 1375, 1811, 2266, 2441, 2630, 2896, 3085, 3260, 3566, 3715, 4021, 4196]),
    ((8304721920000,27047774650367),12,0,1365,150,[3, 5, 7, 13],[10, 17, 62, 160, 290, 335, 472, 517, 647, 745, 790, 797, 920, 1070, 1102, 1252, 1375])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_820 (n : ℕ) (hr : n%4095=820) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 820 n (by decide) hr large [
    ((1612173,5503679),2,0,315,63,[3, 3, 5, 7],[8, 10, 73, 80, 143, 190, 253, 260, 323]),
    ((4818528,7154783),1,0,819,234,[3, 3, 7, 13],[205, 335, 569, 790, 1024]),
    ((5767168,23587199),3,0,315,64,[3, 3, 5, 7],[4, 5, 40, 95, 130, 194, 229, 284, 319]),
    ((9934848,40642559),5,0,105,21,[3, 5, 7],[1, 10, 31, 50, 71, 80, 85, 101, 106]),
    ((36044800,163860479),6,0,105,20,[3, 5, 7],[5, 25, 40, 53, 68, 88, 95, 103, 110]),
    ((158957568,658022399),7,0,105,21,[3, 5, 7],[20, 34, 44, 55, 65, 79, 100, 104, 125]),
    ((568187928,1946609279),1,2,105,21,[3, 5, 7, 11, 11],[1, 10, 31, 50, 71, 80, 85, 101, 106]),
    ((1202116608,5364817919),5,1,105,21,[3, 5, 7, 11],[16, 20, 41, 55, 65, 76, 86, 100, 121]),
    ((3174339168,13561067519),2,1,1365,273,[3, 5, 7, 11, 13],[160, 433, 485, 758, 940, 1070, 1213, 1343, 1525]),
    ((9091006848,38932185599),3,2,105,21,[3, 5, 7, 11, 11],[20, 34, 44, 55, 65, 79, 100, 104, 125]),
    ((23622320128,102953410559),9,0,315,64,[3, 3, 5, 7],[5, 40, 95, 130, 131, 166, 221, 256, 320]),
    ((74621747200,290770421759),6,0,4095,910,[3, 3, 5, 7, 13],[383, 760, 1670, 1930, 2398, 2840, 3308, 3568, 4478]),
    ((213709619200,846874828799),7,1,315,70,[3, 3, 5, 7, 11],[19, 89, 109, 145, 179, 215, 235, 305, 334]),
    ((812630827008,3936584171519),6,1,1365,273,[3, 5, 7, 11, 13],[10, 218, 283, 400, 673, 920, 1193, 1310, 1375]),
    ((3567467757568,16119871447679),2,2,4095,832,[3, 3, 5, 7, 11, 11, 13],[830, 1285, 2000, 2455, 2468, 2923, 3638, 4093, 4925]),
    ((15639026136448,27047774650367),3,2,4095,871,[3, 3, 5, 7, 11, 11, 13],[415, 1000, 1234, 1819, 2690, 3275, 3509, 4094, 4510])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_850 (n : ℕ) (hr : n%4095=850) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 850 n (by decide) hr large [
    ((1612173,5503679),2,0,315,63,[3, 3, 5, 7],[20, 83, 110, 160, 173, 223, 250, 313, 335]),
    ((4818528,17886959),2,0,585,117,[3, 3, 5, 13],[20, 133, 250, 263, 358, 380, 475, 488, 605]),
    ((13384800,102735359),2,0,1365,195,[3, 5, 7, 13],[20, 55, 68, 215, 250, 293, 328, 475, 488, 523, 670, 748, 943, 965, 1160, 1238, 1385]),
    ((84515200,1001669759),2,0,4095,490,[3, 3, 5, 7, 13],[20, 250, 475, 488, 943, 965, 1420, 1433, 1658, 1888, 2113, 2603, 2945, 3058, 3400, 3890, 4115]),
    ((969971200,17743864319),4,0,4095,415,[3, 3, 5, 7, 13],[5, 122, 355, 472, 850, 1265, 1382, 1552, 1760, 2110, 2462, 2812, 3020, 3190, 3307, 3722, 4100]),
    ((15333120000,240224624639),4,1,1365,150,[3, 5, 7, 11, 13],[17, 115, 160, 167, 290, 440, 472, 622, 745, 752, 797, 895, 1025, 1070, 1207, 1252, 1382]),
    ((211331122200,3454258167359),1,2,4095,405,[3, 3, 5, 7, 11, 11, 13],[125, 530, 775, 881, 1126, 1531, 1700, 1945, 2231, 2350, 2701, 3050, 3401, 3520, 3806, 4051, 4220]),
    ((2388139573248,27047774650367),6,1,4095,468,[3, 3, 5, 7, 11, 13],[40, 383, 643, 950, 1210, 1553, 1678, 1930, 2120, 2588, 2840, 2848, 3100, 3568, 3758, 4010, 4135])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_1198 (n : ℕ) (hr : n%4095=1198) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 1198 n (by decide) hr large [
    ((1612173,7154783),1,0,819,126,[3, 3, 7, 13],[34, 142, 268, 272, 398, 506, 632, 727, 853]),
    ((6899200,9999359),4,0,105,35,[3, 5, 7],[16, 41, 76, 86, 121]),
    ((9295000,22014719),1,0,1365,325,[3, 5, 7, 13],[233, 268, 398, 688, 818, 853, 1178, 1273, 1598]),
    ((19604992,60662783),4,0,273,59,[3, 7, 13],[34, 79, 86, 118, 125, 170, 209, 268, 307]),
    ((54089728,246564863),5,0,273,49,[3, 7, 13],[17, 43, 59, 85, 134, 176, 199, 241, 290]),
    ((201180672,591462143),4,0,819,189,[3, 3, 7, 13],[34, 79, 209, 268, 398, 443, 632, 664, 853]),
    ((529514392,944431487),1,1,819,223,[3, 3, 7, 11, 13],[46, 152, 215, 334, 397, 620, 683, 802, 865]),
    ((870963808,4407346943),2,1,819,143,[3, 3, 7, 11, 13],[23, 76, 167, 310, 401, 517, 608, 751, 842]),
    ((3782339968,18888629759),3,1,819,149,[3, 3, 7, 11, 13],[38, 155, 304, 421, 493, 610, 668, 785, 857]),
    ((15952578048,78073003007),4,1,819,153,[3, 3, 7, 11, 13],[19, 152, 305, 334, 487, 620, 656, 802, 838]),
    ((74621747200,290770421759),6,0,4095,910,[3, 3, 5, 7, 13],[509, 634, 1544, 1804, 2524, 2714, 3434, 3694, 4604]),
    ((221551525888,1025709834239),11,0,273,49,[3, 7, 13],[22, 71, 113, 136, 178, 227, 253, 269, 295]),
    ((824036032512,2499557179391),10,0,819,189,[3, 3, 7, 13],[83, 142, 272, 317, 506, 538, 727, 772, 902]),
    ((1374120140800,9519869399039),5,1,4095,710,[3, 3, 5, 7, 11, 13],[328, 653, 1238, 1948, 2533, 2858, 3443, 3838, 4423]),
    ((9155955916800,27047774650367),11,0,1365,315,[3, 5, 7, 13],[22, 227, 542, 617, 682, 932, 997, 1072, 1387])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_1240 (n : ℕ) (hr : n%4095=1240) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 1240 n (by decide) hr large [
    ((1612173,1834559),2,0,195,35,[3, 5, 13],[20, 55, 68, 85, 98, 133, 163, 185, 215]),
    ((1627648,2419199),3,0,105,34,[3, 5, 7],[4, 5, 19, 25, 40, 74, 89, 95, 109]),
    ((2366848,5503679),2,0,315,82,[3, 3, 5, 7],[50, 85, 113, 148, 185, 220, 248, 283, 365]),
    ((4818528,22014719),1,0,1365,234,[3, 5, 7, 13],[170, 331, 370, 391, 461, 625, 695, 716, 755, 916, 1150, 1171, 1210, 1241, 1280, 1301, 1535]),
    ((15228928,102735359),2,0,1365,208,[3, 5, 7, 13],[85, 185, 358, 458, 575, 605, 640, 848, 878, 913, 995, 1030, 1060, 1268, 1303, 1333, 1450]),
    ((53539200,440294399),3,0,1365,195,[3, 5, 7, 13],[179, 229, 320, 424, 439, 515, 530, 634, 725, 775, 970, 985, 1139, 1180, 1334, 1349, 1544]),
    ((291491200,4292870399),3,0,4095,455,[3, 3, 5, 7, 13],[439, 515, 970, 1334, 1685, 1789, 2090, 2140, 2504, 2545, 2909, 2959, 3260, 3364, 3715, 4079, 4534]),
    ((3426508800,29822607359),6,0,1365,195,[3, 5, 7, 13],[40, 53, 193, 235, 313, 508, 635, 830, 908, 950, 1090, 1103, 1145, 1223, 1285, 1363, 1405]),
    ((24085946368,290770421759),6,0,4095,517,[3, 3, 5, 7, 13],[313, 830, 1145, 1285, 1600, 2000, 2315, 2455, 2468, 2770, 2783, 2923, 3238, 3638, 3953, 4093, 4408]),
    ((266732666200,3454258167359),1,2,4095,455,[3, 3, 5, 7, 11, 11, 13],[101, 281, 556, 736, 920, 1100, 1375, 1555, 1856, 2311, 2621, 2675, 3076, 3130, 3440, 3895, 4196]),
    ((3296144130048,27047774650367),11,0,1365,189,[3, 5, 7, 13],[50, 115, 134, 199, 290, 479, 505, 589, 680, 745, 869, 934, 1025, 1109, 1135, 1324, 1415])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_1315 (n : ℕ) (hr : n%4095=1315) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 1315 n (by decide) hr large [
    ((1612173,3832919),1,0,585,126,[3, 3, 5, 13],[25, 151, 155, 281, 376, 385, 506, 515, 610]),
    ((2141568,7862399),3,0,195,39,[3, 5, 13],[29, 55, 80, 94, 119, 145, 184, 185, 224]),
    ((6899200,9999359),4,0,105,35,[3, 5, 7],[25, 32, 67, 95, 130]),
    ((9011200,11750399),7,0,15,5,[3, 5],[4, 5, 10, 14, 19]),
    ((11404800,32497919),4,0,195,45,[3, 5, 13],[40, 47, 92, 112, 125, 157, 170, 190, 235]),
    ((29196288,76658399),3,0,585,144,[3, 3, 5, 13],[94, 184, 185, 275, 419, 445, 509, 535, 679]),
    ((34265088,132088319),5,0,195,39,[3, 5, 13],[20, 46, 56, 85, 95, 121, 160, 176, 215]),
    ((119640928,242161919),2,1,195,53,[3, 5, 11, 13],[10, 23, 50, 88, 115, 128, 140, 193, 205]),
    ((140819800,505945439),1,1,585,115,[3, 3, 5, 11, 13],[35, 46, 100, 215, 280, 386, 451, 566, 620]),
    ((419747328,1819883519),4,0,1365,273,[3, 5, 7, 13],[235, 242, 515, 697, 872, 970, 1145, 1327, 1600]),
    ((1233543168,5192328959),6,0,585,117,[3, 3, 5, 13],[23, 140, 158, 275, 283, 400, 418, 535, 608]),
    ((4146075648,17435658239),5,1,195,39,[3, 5, 11, 13],[11, 16, 50, 55, 76, 115, 146, 185, 206]),
    ((13356851200,70296145919),6,1,195,35,[3, 5, 11, 13],[8, 25, 38, 73, 103, 125, 155, 190, 203]),
    ((47757918208,290770421759),6,0,4095,728,[3, 3, 5, 7, 13],[400, 743, 1310, 2038, 2290, 2948, 3200, 3928, 4495]),
    ((149258723328,685387422719),6,1,585,117,[3, 3, 5, 11, 13],[25, 38, 155, 268, 385, 398, 493, 515, 610]),
    ((576797900800,2752343193599),7,1,585,115,[3, 3, 5, 11, 13],[19, 134, 199, 305, 370, 485, 539, 550, 604]),
    ((2617942835200,15808330137599),7,1,1365,245,[3, 5, 7, 11, 13],[134, 344, 589, 680, 799, 890, 1135, 1345, 1499]),
    ((12222353651200,27047774650367),4,3,195,35,[3, 5, 11, 11, 11, 13],[25, 47, 77, 112, 125, 142, 155, 190, 220])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_1456 (n : ℕ) (hr : n%4095=1456) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 1456 n (by decide) hr large [
    ((1612173,2419199),3,0,105,28,[3, 5, 7],[16, 23, 28, 56, 58, 86, 91, 98, 121]),
    ((2252800,2926079),6,0,15,5,[3, 5],[1, 2, 7, 11, 16]),
    ((2914912,7154783),1,0,819,182,[3, 3, 7, 13],[91, 98, 260, 280, 442, 449, 631, 728, 910]),
    ((3110272,22014719),1,0,1365,188,[3, 5, 7, 13],[7, 169, 182, 364, 442, 449, 637, 644, 722, 904, 917, 1079, 1099, 1177, 1274, 1352, 1372]),
    ((12047200,102735359),2,0,1365,185,[3, 5, 7, 13],[91, 182, 221, 322, 361, 452, 637, 676, 686, 767, 907, 1001, 1141, 1222, 1232, 1271, 1456]),
    ((101128192,440294399),3,0,1365,268,[3, 5, 7, 13],[91, 161, 226, 338, 343, 611, 616, 728, 793, 863, 1001, 1066, 1136, 1183, 1253, 1318, 1456]),
    ((160855552,1819883519),4,0,1365,169,[3, 5, 7, 13],[113, 169, 308, 364, 533, 568, 659, 728, 763, 854, 988, 1079, 1114, 1183, 1274, 1309, 1478]),
    ((746217472,7396945919),5,0,1365,182,[3, 5, 7, 13],[154, 182, 284, 364, 427, 494, 557, 637, 739, 767, 949, 1012, 1064, 1222, 1274, 1337, 1519]),
    ((5643269632,132220408319),2,1,4095,364,[3, 3, 5, 7, 11, 13],[182, 281, 637, 736, 1001, 1352, 1456, 1807, 2171, 2387, 2626, 2842, 3206, 3557, 3661, 4012, 4277]),
    ((102399311872,1167660748799),7,0,4095,533,[3, 3, 5, 7, 13],[71, 91, 253, 721, 728, 1261, 1358, 1891, 1898, 2366, 2528, 2548, 2996, 3178, 3536, 3718, 4166]),
    ((658864340992,7690945167359),10,0,1365,169,[3, 5, 7, 13],[56, 91, 182, 316, 407, 442, 511, 602, 637, 806, 862, 1001, 1057, 1226, 1261, 1352, 1421]),
    ((5927997418200,27047774650367),1,3,1365,195,[3, 5, 7, 11, 11, 11, 13],[134, 169, 182, 329, 364, 407, 442, 589, 602, 637, 784, 862, 1057, 1079, 1274, 1352, 1499])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_1651 (n : ℕ) (hr : n%4095=1651) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 1651 n (by decide) hr large [
    ((1612173,1834559),2,0,195,39,[3, 5, 13],[26, 52, 62, 91, 101, 127, 166, 182, 221]),
    ((1724800,2419199),3,0,105,35,[3, 5, 7],[1, 8, 43, 71, 106]),
    ((2338072,3832919),1,0,585,163,[3, 3, 5, 13],[59, 104, 202, 247, 319, 364, 527, 572, 644]),
    ((3807232,17886959),2,0,585,104,[3, 3, 5, 13],[52, 101, 182, 286, 322, 416, 452, 556, 637]),
    ((17036800,23569919),4,1,15,5,[3, 5, 11],[4, 8, 13, 14, 19]),
    ((20956672,32497919),4,0,195,61,[3, 5, 13],[13, 74, 104, 113, 139, 143, 169, 178, 208]),
    ((27596800,40642559),5,0,105,35,[3, 5, 7],[2, 37, 44, 79, 107]),
    ((34927200,102735359),2,0,1365,315,[3, 5, 7, 13],[247, 296, 611, 751, 842, 1066, 1157, 1297, 1612]),
    ((64782432,242161919),2,1,195,39,[3, 5, 11, 13],[26, 47, 52, 86, 91, 112, 151, 182, 221]),
    ((208700800,1037836799),3,1,195,35,[3, 5, 11, 13],[13, 26, 43, 56, 91, 121, 143, 173, 208]),
    ((971140192,2361078719),2,1,585,151,[3, 3, 5, 11, 13],[26, 91, 242, 307, 377, 442, 476, 541, 611]),
    ((1987172352,10118908799),3,1,585,108,[3, 3, 5, 11, 13],[13, 121, 221, 238, 338, 446, 481, 563, 598]),
    ((9576742912,20851084799),7,0,585,163,[3, 3, 5, 13],[13, 58, 221, 266, 338, 383, 481, 526, 598]),
    ((15594422272,83567877119),8,0,585,104,[3, 3, 5, 13],[29, 133, 169, 263, 299, 403, 484, 533, 614]),
    ((60443615232,290770421759),6,0,4095,819,[3, 3, 5, 7, 13],[442, 701, 1261, 1702, 2521, 2717, 3536, 3977, 4537]),
    ((265348841472,1131380490239),8,1,195,39,[3, 5, 11, 13],[13, 44, 83, 104, 109, 143, 148, 169, 208]),
    ((854838476800,4529950064639),9,1,195,35,[3, 5, 11, 13],[22, 52, 74, 104, 139, 152, 169, 182, 217]),
    ((4522095542272,15808330137599),7,1,1365,322,[3, 5, 7, 11, 13],[218, 491, 533, 673, 806, 946, 988, 1261, 1583]),
    ((14269871030272,27047774650367),6,2,585,104,[3, 3, 5, 11, 11, 13],[16, 52, 146, 182, 286, 367, 416, 497, 601])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_1708 (n : ℕ) (hr : n%4095=1708) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 1708 n (by decide) hr large [
    ((1612173,3424511),2,0,273,52,[3, 7, 13],[7, 46, 98, 133, 137, 172, 224, 263, 280]),
    ((2914912,7154783),1,0,819,182,[3, 3, 7, 13],[1, 71, 253, 287, 469, 539, 638, 721, 820]),
    ((5948800,22014719),1,0,1365,260,[3, 5, 7, 13],[253, 448, 638, 833, 1093, 1163, 1288, 1358, 1618]),
    ((20614528,24216191),2,1,63,22,[3, 3, 7, 11],[7, 29, 43, 56, 70]),
    ((23795200,32497919),4,0,195,65,[3, 5, 13],[31, 56, 121, 161, 226]),
    ((27596800,40642559),5,0,105,35,[3, 5, 7],[28, 53, 88, 98, 133]),
    ((37180000,102735359),2,0,1365,325,[3, 5, 7, 13],[224, 319, 644, 679, 809, 1099, 1229, 1264, 1589]),
    ((78419968,246564863),5,0,273,59,[3, 7, 13],[28, 35, 67, 74, 119, 158, 217, 256, 301]),
    ((216358912,994086911),6,0,273,49,[3, 7, 13],[14, 37, 79, 128, 154, 170, 196, 245, 287]),
    ((460675072,1937295359),3,1,273,52,[3, 7, 11, 13],[35, 74, 112, 151, 203, 217, 242, 256, 308]),
    ((1766195200,4292870399),3,0,4095,1120,[3, 3, 5, 7, 13],[322, 632, 1087, 2207, 2387, 2662, 2842, 3962, 4417]),
    ((3898605568,15999320063),8,0,273,52,[3, 7, 13],[32, 49, 88, 140, 175, 179, 214, 266, 305]),
    ((11939479552,38922024959),7,0,819,182,[3, 3, 7, 13],[64, 98, 280, 350, 449, 532, 631, 701, 883]),
    ((34117256800,132220408319),2,1,4095,895,[3, 3, 5, 7, 11, 13],[29, 434, 484, 889, 1604, 2059, 2954, 3409, 4124]),
    ((77623920000,566658892799),3,1,4095,675,[3, 3, 5, 7, 11, 13],[217, 242, 802, 1477, 2062, 2492, 3077, 3752, 4312]),
    ((436142080000,2342190090239),4,1,4095,800,[3, 3, 5, 7, 11, 13],[121, 401, 1031, 1246, 1876, 2156, 2786, 3586, 4216]),
    ((1886925094912,8455906787327),9,1,273,52,[3, 7, 11, 13],[4, 56, 70, 95, 109, 161, 200, 238, 277]),
    ((8181906163200,27047774650367),4,2,1365,315,[3, 5, 7, 11, 11, 13],[11, 196, 326, 466, 781, 791, 1106, 1246, 1376])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_1963 (n : ℕ) (hr : n%4095=1963) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 1963 n (by decide) hr large [
    ((1612173,3424511),2,0,273,62,[3, 7, 13],[13, 26, 62, 104, 166, 208, 244, 257, 286]),
    ((1953688,7154783),1,0,819,149,[3, 3, 7, 13],[52, 124, 241, 299, 416, 488, 605, 754, 871]),
    ((6899200,22014719),1,0,1365,280,[3, 5, 7, 13],[143, 208, 488, 598, 878, 943, 1118, 1333, 1508]),
    ((8239968,33388991),2,0,819,153,[3, 3, 7, 13],[26, 62, 208, 244, 377, 530, 559, 712, 845]),
    ((29196288,53254655),6,0,63,18,[3, 3, 7],[13, 31, 41, 59, 76]),
    ((50828800,76658399),3,0,585,190,[3, 3, 5, 13],[122, 247, 382, 572, 707]),
    ((56320000,102735359),2,0,1365,400,[3, 5, 7, 13],[104, 244, 299, 439, 559, 754, 1154, 1349, 1469]),
    ((89413632,246564863),5,0,273,63,[3, 7, 13],[13, 26, 76, 89, 104, 167, 208, 271, 286]),
    ((243662848,994086911),6,0,273,52,[3, 7, 13],[13, 38, 52, 104, 143, 181, 220, 272, 286]),
    ((709772800,4292870399),3,0,4095,710,[3, 3, 5, 7, 13],[122, 832, 1417, 1742, 2327, 2722, 3307, 3632, 4217]),
    ((1842700288,9692347391),6,0,819,143,[3, 3, 7, 13],[13, 104, 220, 311, 454, 545, 598, 689, 832]),
    ((8002306048,38922024959),7,0,819,149,[3, 3, 7, 13],[52, 110, 227, 299, 416, 565, 682, 754, 871]),
    ((33750908928,155993370623),8,0,819,153,[3, 3, 7, 13],[26, 55, 208, 341, 377, 523, 559, 692, 845]),
    ((81819061632,537329048255),2,2,819,126,[3, 3, 7, 11, 11, 13],[52, 178, 286, 412, 416, 542, 650, 776, 871]),
    ((337748426752,1279389855743),6,1,819,176,[3, 3, 7, 11, 13],[20, 124, 286, 299, 475, 488, 650, 754, 839]),
    ((1053985996800,4679801118719),8,0,4095,855,[3, 3, 5, 7, 13],[26, 341, 1196, 1511, 1846, 2161, 3016, 3331, 4121]),
    ((2907229388800,18737520721919),9,0,4095,710,[3, 3, 5, 7, 13],[13, 598, 923, 1508, 2218, 2803, 3128, 3713, 4108]),
    ((7547700379648,27047774650367),12,0,819,143,[3, 3, 7, 13],[13, 104, 157, 248, 391, 482, 598, 689, 832])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_2038 (n : ℕ) (hr : n%4095=2038) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 2038 n (by decide) hr large [
    ((1612173,3424511),2,0,273,65,[3, 7, 13],[8, 73, 80, 106, 164, 190, 197, 262, 281]),
    ((1799512,7154783),1,0,819,143,[3, 3, 7, 13],[121, 212, 328, 419, 562, 653, 706, 797, 940]),
    ((5412352,14676479),3,0,273,62,[3, 7, 13],[4, 40, 53, 82, 95, 131, 173, 235, 277]),
    ((7814752,33388991),2,0,819,149,[3, 3, 7, 13],[106, 164, 281, 353, 470, 619, 736, 808, 925]),
    ((32959872,143095679),3,0,819,153,[3, 3, 7, 13],[53, 82, 235, 368, 404, 550, 586, 719, 872]),
    ((116785152,213857279),7,0,63,18,[3, 3, 7],[13, 23, 41, 58, 76]),
    ((203315200,316854719),4,0,585,190,[3, 3, 5, 13],[41, 176, 301, 436, 626]),
    ((225280000,440294399),3,0,1365,400,[3, 5, 7, 13],[82, 277, 677, 872, 992, 1132, 1187, 1327, 1447]),
    ((357654528,994086911),6,0,273,63,[3, 7, 13],[5, 46, 109, 124, 137, 187, 200, 215, 278]),
    ((974651392,3992002559),7,0,273,52,[3, 7, 13],[23, 62, 100, 139, 191, 205, 230, 244, 296]),
    ((2839091200,17743864319),4,0,4095,710,[3, 3, 5, 7, 13],[41, 436, 1021, 1346, 1931, 2641, 3226, 3551, 4136]),
    ((7370801152,38922024959),7,0,819,143,[3, 3, 7, 13],[23, 139, 230, 373, 464, 517, 608, 751, 842]),
    ((32009224192,155993370623),8,0,819,149,[3, 3, 7, 13],[115, 232, 304, 421, 479, 596, 668, 785, 934]),
    ((135003635712,624584024063),9,0,819,153,[3, 3, 7, 13],[116, 152, 298, 334, 467, 620, 649, 802, 935]),
    ((327276246528,2302838778239),3,2,819,126,[3, 3, 7, 11, 11, 13],[79, 205, 209, 335, 443, 569, 664, 790, 898]),
    ((2177409520000,7085657779199),3,2,1365,325,[3, 5, 7, 11, 11, 13],[62, 352, 482, 517, 842, 937, 1262, 1297, 1427]),
    ((5778708103168,20591124922367),8,1,819,182,[3, 3, 7, 11, 13],[118, 170, 251, 352, 433, 485, 667, 755, 937]),
    ((11628917555200,27047774650367),10,0,4095,710,[3, 3, 5, 7, 13],[149, 734, 1129, 1714, 2039, 2624, 3334, 3919, 4244])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_2110 (n : ℕ) (hr : n%4095=2110) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 2110 n (by decide) hr large [
    ((1612173,5503679),2,0,315,63,[3, 3, 5, 7],[20, 83, 110, 160, 173, 223, 250, 313, 335]),
    ((4695768,15966719),1,1,105,21,[3, 5, 7, 11],[10, 20, 31, 41, 55, 76, 80, 101, 115]),
    ((11659648,102735359),2,0,1365,182,[3, 5, 7, 13],[40, 118, 230, 313, 425, 503, 685, 698, 755, 880, 950, 958, 1028, 1153, 1210, 1223, 1405]),
    ((75457888,1001669759),2,0,4095,463,[3, 3, 5, 7, 13],[313, 425, 880, 1028, 1483, 1595, 2050, 2063, 2315, 2518, 2770, 3233, 3485, 3688, 3940, 3953, 4408]),
    ((541235200,7396945919),5,0,1365,155,[3, 5, 7, 13],[5, 110, 265, 356, 370, 460, 461, 551, 565, 656, 811, 916, 1006, 1111, 1175, 1280, 1370]),
    ((4663859200,72120222719),5,0,4095,455,[3, 3, 5, 7, 13],[110, 461, 551, 565, 916, 1006, 1280, 1370, 1721, 1735, 1825, 2176, 2540, 2995, 3386, 3841, 4205]),
    ((32983244800,566658892799),3,1,4095,440,[3, 3, 5, 7, 11, 13],[40, 419, 859, 950, 1210, 1615, 1769, 2029, 2120, 2434, 2525, 2785, 2939, 3344, 3604, 3695, 4135]),
    ((309075509248,4679801118719),8,0,4095,463,[3, 3, 5, 7, 13],[160, 272, 727, 740, 992, 1195, 1447, 1910, 2162, 2365, 2617, 2630, 3085, 3197, 3652, 3800, 4255]),
    ((4009134019968,27047774650367),3,2,4095,441,[3, 3, 5, 7, 11, 11, 13],[110, 304, 565, 929, 1370, 1384, 1825, 1865, 2189, 2320, 2644, 2684, 3125, 3139, 3580, 3944, 4205])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_2155 (n : ℕ) (hr : n%4095=2155) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 2155 n (by decide) hr large [
    ((1612173,1834559),2,0,195,45,[3, 5, 13],[8, 28, 73, 80, 125, 145, 158, 190, 203]),
    ((1824768,3832919),1,0,585,144,[3, 3, 5, 13],[95, 121, 185, 211, 355, 445, 446, 536, 680]),
    ((2141568,7862399),3,0,195,39,[3, 5, 13],[4, 14, 40, 79, 95, 134, 160, 170, 199]),
    ((6899200,9999359),4,0,105,35,[3, 5, 7],[25, 32, 67, 95, 130]),
    ((9011200,11750399),7,0,15,5,[3, 5],[4, 5, 10, 14, 19]),
    ((10780000,22014719),1,0,1365,350,[3, 5, 7, 13],[95, 445, 536, 550, 641, 991, 1096, 1355, 1460]),
    ((15228928,32497919),4,0,195,52,[3, 5, 13],[2, 7, 20, 67, 80, 85, 137, 145, 197]),
    ((26234208,102735359),2,0,1365,273,[3, 5, 7, 13],[268, 275, 548, 730, 905, 1003, 1178, 1360, 1633]),
    ((77096448,316854719),4,0,585,117,[3, 3, 5, 13],[67, 85, 202, 275, 392, 410, 527, 535, 652]),
    ((259129728,1037836799),3,1,195,39,[3, 5, 11, 13],[19, 50, 89, 110, 115, 149, 154, 175, 214]),
    ((834803200,4289725439),4,1,195,35,[3, 5, 11, 13],[25, 55, 77, 107, 142, 155, 172, 185, 220]),
    ((2984869888,17743864319),4,0,4095,728,[3, 3, 5, 7, 13],[67, 410, 977, 1705, 1957, 2615, 2867, 3595, 4162]),
    ((9328670208,41824823039),4,1,585,117,[3, 3, 5, 11, 13],[25, 142, 155, 250, 272, 367, 380, 497, 610]),
    ((36049868800,169997667839),5,1,585,115,[3, 3, 5, 11, 13],[71, 125, 136, 190, 305, 370, 476, 541, 656]),
    ((163621427200,976396861439),5,1,1365,245,[3, 5, 7, 11, 13],[151, 305, 515, 760, 851, 970, 1061, 1306, 1516]),
    ((763897103200,3574794263039),2,3,195,35,[3, 5, 11, 11, 11, 13],[25, 38, 55, 68, 103, 133, 155, 185, 220]),
    ((3419353907200,18128656465919),10,1,195,35,[3, 5, 11, 13],[10, 23, 40, 53, 88, 118, 140, 170, 205]),
    ((12226027061248,27047774650367),10,0,4095,728,[3, 3, 5, 7, 13],[193, 760, 1103, 1670, 2398, 2650, 3308, 3560, 4288])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_2215 (n : ℕ) (hr : n%4095=2215) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 2215 n (by decide) hr large [
    ((1612173,7154783),1,0,819,135,[3, 3, 7, 13],[110, 227, 313, 430, 565, 677, 682, 794, 929]),
    ((4695768,15966719),1,1,105,21,[3, 5, 7, 11],[10, 20, 31, 41, 55, 76, 80, 101, 115]),
    ((13384800,102735359),2,0,1365,195,[3, 5, 7, 13],[20, 55, 68, 215, 250, 293, 328, 475, 488, 523, 670, 748, 943, 965, 1160, 1238, 1385]),
    ((77096448,1001669759),2,0,4095,468,[3, 3, 5, 7, 13],[55, 215, 523, 748, 1160, 1385, 1693, 1853, 2035, 2330, 2798, 2980, 3023, 3205, 3673, 3968, 4150]),
    ((804722688,7396945919),5,0,1365,189,[3, 5, 7, 13],[41, 61, 145, 230, 236, 425, 496, 685, 691, 776, 860, 880, 971, 1055, 1231, 1315, 1406]),
    ((4787673088,72120222719),5,0,4095,461,[3, 3, 5, 7, 13],[145, 496, 685, 971, 1315, 1601, 1790, 2141, 2420, 2771, 2791, 2960, 3421, 3590, 3610, 3961, 4240]),
    ((35270435200,566658892799),3,1,4095,455,[3, 3, 5, 7, 11, 13],[34, 425, 880, 1244, 1595, 1685, 1699, 2050, 2140, 2414, 2504, 2855, 2869, 2959, 3310, 3674, 4129]),
    ((315787051008,4679801118719),8,0,4095,468,[3, 3, 5, 7, 13],[62, 370, 530, 712, 1007, 1475, 1657, 1700, 1882, 2350, 2645, 2827, 2987, 3295, 3520, 3932, 4157]),
    ((2337383538688,27047774650367),6,1,4095,463,[3, 3, 5, 7, 11, 13],[110, 313, 565, 1028, 1280, 1483, 1735, 1748, 2203, 2315, 2770, 2918, 3373, 3485, 3940, 3953, 4205])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_2260 (n : ℕ) (hr : n%4095=2260) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 2260 n (by decide) hr large [
    ((1612173,3832919),1,0,585,130,[3, 3, 5, 13],[11, 61, 115, 191, 245, 295, 425, 466, 596]),
    ((2979328,7862399),3,0,195,46,[3, 5, 13],[19, 25, 64, 110, 149, 155, 175, 194, 214]),
    ((5282200,22014719),1,0,1365,245,[3, 5, 7, 13],[11, 256, 466, 620, 830, 1075, 1166, 1285, 1376]),
    ((16195608,51891839),1,1,195,39,[3, 5, 11, 13],[1, 40, 41, 80, 106, 131, 145, 170, 196]),
    ((34265088,132088319),5,0,195,39,[3, 5, 13],[16, 55, 86, 125, 146, 151, 185, 190, 211]),
    ((110387200,532546559),6,0,195,35,[3, 5, 13],[8, 43, 73, 95, 125, 160, 173, 190, 203]),
    ((513660928,1287861119),5,0,585,151,[3, 3, 5, 13],[55, 125, 190, 341, 406, 476, 541, 575, 640]),
    ((1051066368,5192328959),6,0,585,108,[3, 3, 5, 13],[95, 203, 238, 320, 355, 463, 563, 580, 680]),
    ((3174339168,13561067519),2,1,1365,273,[3, 5, 7, 11, 13],[53, 235, 410, 508, 683, 865, 1138, 1145, 1418]),
    ((12203327488,34317803519),9,0,195,46,[3, 5, 13],[1, 20, 40, 46, 85, 131, 170, 176, 196]),
    ((31354697088,126529603199),3,2,195,39,[3, 5, 11, 11, 13],[29, 34, 55, 94, 125, 164, 185, 190, 224]),
    ((101011187200,522989026559),4,2,195,35,[3, 5, 11, 11, 13],[17, 47, 82, 95, 112, 125, 160, 190, 212]),
    ((452145971200,2198218014719),12,0,195,35,[3, 5, 13],[5, 22, 35, 70, 100, 122, 152, 187, 200]),
    ((1686185932288,7468766585279),1,3,585,104,[3, 3, 5, 11, 11, 11, 13],[20, 101, 205, 241, 335, 371, 475, 556, 605]),
    ((6145520629248,27047774650367),4,2,1365,273,[3, 5, 7, 11, 11, 13],[212, 485, 632, 667, 905, 940, 1087, 1360, 1577])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_2605 (n : ℕ) (hr : n%4095=2605) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 2605 n (by decide) hr large [
    ((1612173,3832919),1,0,585,109,[3, 3, 5, 13],[40, 131, 175, 266, 365, 391, 500, 526, 625]),
    ((1824768,5503679),2,0,315,72,[3, 3, 5, 7],[38, 43, 115, 155, 178, 218, 290, 295, 353]),
    ((4818528,22014719),1,0,1365,234,[3, 5, 7, 13],[170, 331, 370, 391, 461, 625, 695, 716, 755, 916, 1150, 1171, 1210, 1241, 1280, 1301, 1535]),
    ((21475168,214643519),1,0,4095,494,[3, 3, 5, 7, 13],[391, 625, 716, 1210, 1301, 1535, 1696, 2120, 2281, 2515, 2606, 3100, 3191, 3425, 3901, 4010, 4486]),
    ((158957568,1819883519),4,0,1365,168,[3, 5, 7, 13],[160, 212, 265, 317, 485, 590, 667, 772, 797, 902, 940, 1045, 1070, 1175, 1252, 1357, 1525]),
    ((689920000,17743864319),4,0,4095,350,[3, 3, 5, 7, 13],[212, 265, 590, 797, 940, 1175, 1525, 1850, 2137, 2435, 2722, 3047, 3397, 3632, 3775, 3982, 4307]),
    ((4663859200,72120222719),5,0,4095,455,[3, 3, 5, 7, 13],[106, 295, 470, 925, 1361, 1816, 1991, 2180, 2446, 2635, 2810, 3116, 3265, 3571, 3746, 3935, 4201]),
    ((71759171968,566658892799),3,1,4095,649,[3, 3, 5, 7, 11, 13],[554, 724, 815, 1165, 1634, 1660, 1984, 2075, 2479, 2570, 2894, 2920, 3389, 3739, 3830, 4000, 4649]),
    ((298486988800,4679801118719),8,0,4095,455,[3, 3, 5, 7, 13],[227, 682, 920, 1037, 1375, 1492, 1865, 1982, 2320, 2437, 2675, 3130, 3377, 3620, 3832, 4075, 4322]),
    ((2825912320000,27047774650367),10,0,4095,350,[3, 3, 5, 7, 13],[230, 373, 580, 905, 958, 1283, 1490, 1633, 1868, 2218, 2543, 2830, 3128, 3415, 3740, 4090, 4325])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_2806 (n : ℕ) (hr : n%4095=2806) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 2806 n (by decide) hr large [
    ((1612173,1834559),2,0,195,39,[3, 5, 13],[11, 37, 76, 77, 116, 142, 167, 181, 206]),
    ((1724800,2419199),3,0,105,35,[3, 5, 7],[1, 8, 43, 71, 106]),
    ((2252800,2926079),6,0,15,5,[3, 5],[1, 2, 7, 11, 16]),
    ((2851200,7862399),3,0,195,45,[3, 5, 13],[38, 58, 71, 103, 116, 136, 181, 188, 233]),
    ((7299072,17886959),2,0,585,144,[3, 3, 5, 13],[76, 77, 167, 311, 337, 401, 427, 571, 661]),
    ((8566272,32497919),4,0,195,39,[3, 5, 13],[19, 29, 58, 68, 94, 133, 149, 188, 214]),
    ((29910232,51891839),1,1,195,53,[3, 5, 11, 13],[2, 14, 67, 79, 92, 119, 157, 184, 197]),
    ((43120000,102735359),2,0,1365,350,[3, 5, 7, 13],[37, 142, 401, 506, 856, 947, 961, 1052, 1402]),
    ((90124672,242161919),2,1,195,46,[3, 5, 11, 13],[1, 7, 46, 92, 131, 137, 157, 176, 196]),
    ((148262752,505945439),1,1,585,118,[3, 3, 5, 11, 13],[14, 67, 157, 184, 274, 392, 482, 509, 599]),
    ((308385792,1287861119),5,0,585,117,[3, 3, 5, 13],[94, 112, 229, 302, 419, 437, 554, 562, 679]),
    ((1036518912,4289725439),4,1,195,39,[3, 5, 11, 13],[23, 44, 49, 83, 88, 109, 148, 179, 218]),
    ((3339212800,17435658239),5,1,195,35,[3, 5, 11, 13],[22, 44, 74, 109, 122, 139, 152, 187, 217]),
    ((11939479552,72120222719),5,0,4095,728,[3, 3, 5, 7, 13],[562, 814, 1472, 1724, 2452, 3019, 3362, 3929, 4657]),
    ((37314680832,169997667839),5,1,585,117,[3, 3, 5, 11, 13],[74, 187, 304, 317, 412, 434, 529, 542, 659]),
    ((144199475200,685387422719),6,1,585,115,[3, 3, 5, 11, 13],[37, 152, 206, 217, 271, 386, 451, 557, 622]),
    ((654485708800,3936584171519),6,1,1365,245,[3, 5, 7, 11, 13],[37, 191, 401, 646, 737, 856, 947, 1192, 1402]),
    ((3055588412800,15320546841599),3,3,195,35,[3, 5, 11, 11, 11, 13],[31, 61, 83, 113, 148, 161, 178, 191, 226]),
    ((13677415628800,27047774650367),11,1,195,35,[3, 5, 11, 13],[8, 43, 56, 73, 86, 121, 151, 173, 203])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_2821 (n : ℕ) (hr : n%4095=2821) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 2821 n (by decide) hr large [
    ((1612173,2419199),3,0,105,28,[3, 5, 7],[16, 23, 28, 56, 58, 86, 91, 98, 121]),
    ((2309472,5503679),2,0,315,81,[3, 3, 5, 7],[7, 11, 56, 137, 151, 182, 196, 277, 322]),
    ((3110272,22014719),1,0,1365,188,[3, 5, 7, 13],[7, 169, 182, 364, 442, 449, 637, 644, 722, 904, 917, 1079, 1099, 1177, 1274, 1352, 1372]),
    ((12507352,214643519),1,0,4095,377,[3, 3, 5, 7, 13],[364, 644, 904, 1274, 1372, 1534, 1814, 2002, 2282, 2444, 2542, 2912, 3172, 3452, 3829, 4082, 4459]),
    ((160855552,1819883519),4,0,1365,169,[3, 5, 7, 13],[113, 169, 308, 364, 533, 568, 659, 728, 763, 854, 988, 1079, 1114, 1183, 1274, 1309, 1478]),
    ((1817018368,9692347391),6,0,819,142,[3, 3, 7, 13],[91, 233, 350, 415, 532, 611, 728, 793, 910]),
    ((6448076800,72120222719),5,0,4095,535,[3, 3, 5, 7, 13],[182, 637, 767, 1064, 1222, 1519, 1649, 2104, 2639, 2702, 3094, 3157, 3224, 3287, 3679, 3742, 4277]),
    ((51230113792,1167660748799),7,0,4095,377,[3, 3, 5, 7, 13],[266, 526, 806, 1183, 1436, 1813, 2093, 2353, 2723, 2821, 2983, 3263, 3451, 3731, 3893, 3991, 4361]),
    ((1014302924800,9519869399039),5,1,4095,610,[3, 3, 5, 7, 11, 13],[287, 442, 469, 1079, 1457, 1547, 1639, 1729, 2107, 2717, 2744, 2899, 3277, 3367, 3914, 4004, 4382]),
    ((8763318310912,27047774650367),3,2,4095,652,[3, 3, 5, 7, 11, 11, 13],[533, 596, 988, 1001, 1051, 1456, 1883, 2171, 2338, 2626, 3053, 3458, 3508, 3521, 3913, 3976, 4628])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_3073 (n : ℕ) (hr : n%4095=3073) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 3073 n (by decide) hr large [
    ((1612173,3424511),2,0,273,52,[3, 7, 13],[7, 46, 98, 133, 137, 172, 224, 263, 280]),
    ((2281048,7154783),1,0,819,161,[3, 3, 7, 13],[14, 175, 266, 274, 365, 526, 617, 742, 833]),
    ((5588352,33388991),2,0,819,126,[3, 3, 7, 13],[7, 133, 137, 263, 371, 497, 592, 718, 826]),
    ((27596800,40642559),5,0,105,35,[3, 5, 7],[28, 53, 88, 98, 133]),
    ((37180000,102735359),2,0,1365,325,[3, 5, 7, 13],[224, 319, 644, 679, 809, 1099, 1229, 1264, 1589]),
    ((78419968,246564863),5,0,273,59,[3, 7, 13],[28, 35, 67, 74, 119, 158, 217, 256, 301]),
    ((216358912,994086911),6,0,273,49,[3, 7, 13],[14, 37, 79, 128, 154, 170, 196, 245, 287]),
    ((804722688,2404007423),5,0,819,189,[3, 3, 7, 13],[74, 119, 308, 340, 529, 574, 704, 763, 893]),
    ((2118057568,4407346943),2,1,819,223,[3, 3, 7, 11, 13],[161, 224, 343, 406, 512, 575, 694, 757, 980]),
    ((3483855232,18888629759),3,1,819,143,[3, 3, 7, 11, 13],[112, 203, 256, 347, 490, 581, 697, 788, 931]),
    ((15129359872,78073003007),4,1,819,149,[3, 3, 7, 11, 13],[56, 128, 245, 394, 511, 583, 700, 758, 875]),
    ((77336690200,354282888959),1,2,1365,245,[3, 5, 7, 11, 11, 13],[88, 203, 413, 658, 788, 868, 998, 1243, 1453]),
    ((298486988800,1167660748799),7,0,4095,910,[3, 3, 5, 7, 13],[77, 337, 1247, 1372, 2282, 2542, 3262, 3452, 4172]),
    ((886206103552,4103340294143),12,0,273,49,[3, 7, 13],[2, 28, 77, 119, 142, 184, 233, 259, 275]),
    ((3296144130048,10000670883839),11,0,819,189,[3, 3, 7, 13],[11, 56, 245, 277, 466, 511, 641, 700, 830]),
    ((5496480563200,27047774650367),6,1,4095,710,[3, 3, 5, 7, 11, 13],[14, 599, 994, 1579, 1904, 2489, 3199, 3784, 4109])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_3118 (n : ℕ) (hr : n%4095=3118) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 3118 n (by decide) hr large [
    ((1612173,1834559),2,0,195,65,[3, 5, 13],[64, 89, 154, 194, 259]),
    ((1724800,2419199),3,0,105,35,[3, 5, 7],[17, 52, 62, 97, 122]),
    ((2087008,3424511),2,0,273,77,[3, 7, 13],[76, 89, 103, 167, 181, 194, 271, 272, 349]),
    ((2851200,5503679),2,0,315,90,[3, 3, 5, 7],[34, 124, 209, 299, 349]),
    ((4901248,14676479),3,0,273,59,[3, 7, 13],[38, 97, 136, 181, 188, 220, 227, 272, 311]),
    ((13522432,60662783),4,0,273,49,[3, 7, 13],[19, 68, 94, 110, 136, 185, 227, 250, 292]),
    ((51499800,214643519),1,0,4095,765,[3, 3, 5, 7, 13],[698, 1363, 1543, 2273, 2453, 3118, 3883, 4028, 4793]),
    ((179951200,452035583),2,1,273,65,[3, 7, 11, 13],[40, 59, 124, 131, 157, 215, 241, 248, 313]),
    ((243662848,994086911),6,0,273,52,[3, 7, 13],[17, 34, 73, 125, 160, 164, 199, 251, 290]),
    ((654894592,1937295359),3,1,273,62,[3, 7, 11, 13],[20, 62, 124, 166, 202, 215, 244, 257, 293]),
    ((1522892800,7396945919),5,0,1365,260,[3, 5, 7, 13],[68, 328, 398, 523, 593, 853, 1048, 1238, 1433]),
    ((7001843200,17743864319),4,0,4095,1115,[3, 3, 5, 7, 13],[796, 1111, 1706, 2021, 2551, 2866, 3461, 3776, 4891]),
    ((11516876800,72120222719),5,0,4095,715,[3, 3, 5, 7, 13],[398, 853, 1433, 1888, 2603, 3058, 3323, 3778, 4493]),
    ((50014412800,290770421759),6,0,4095,745,[3, 3, 5, 7, 13],[199, 944, 1529, 1889, 2474, 2764, 3349, 3709, 4294]),
    ((210943180800,1167660748799),7,0,4095,765,[3, 3, 5, 7, 13],[472, 1237, 1382, 2147, 2812, 2992, 3722, 3902, 4567]),
    ((998043025408,4103340294143),12,0,273,52,[3, 7, 13],[31, 83, 122, 139, 178, 230, 265, 269, 304]),
    ((2110927667200,9519869399039),5,1,4095,880,[3, 3, 5, 7, 11, 13],[278, 1088, 1153, 2033, 2098, 2908, 3428, 3853, 4373]),
    ((9029231411200,27047774650367),6,1,4095,910,[3, 3, 5, 7, 11, 13],[139, 544, 1049, 1454, 1714, 2624, 3064, 3974, 4234])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_3475 (n : ℕ) (hr : n%4095=3475) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 3475 n (by decide) hr large [
    ((1612173,3832919),1,0,585,104,[3, 3, 5, 13],[70, 106, 200, 236, 340, 421, 470, 551, 655]),
    ((3807232,14676479),3,0,273,52,[3, 7, 13],[20, 59, 76, 115, 167, 202, 206, 241, 293]),
    ((11659648,102735359),2,0,1365,182,[3, 5, 7, 13],[40, 118, 230, 313, 425, 503, 685, 698, 755, 880, 950, 958, 1028, 1153, 1210, 1223, 1405]),
    ((99999328,1001669759),2,0,4095,533,[3, 3, 5, 7, 13],[118, 503, 685, 755, 1153, 1223, 1405, 1790, 2323, 2393, 2575, 2960, 3043, 3428, 3610, 3680, 4213]),
    ((541235200,7396945919),5,0,1365,155,[3, 5, 7, 13],[5, 110, 265, 356, 370, 460, 461, 551, 565, 656, 811, 916, 1006, 1111, 1175, 1280, 1370]),
    ((6478243200,58118860799),3,1,1365,195,[3, 5, 7, 11, 13],[40, 55, 209, 250, 404, 419, 614, 664, 755, 859, 874, 950, 965, 1069, 1160, 1210, 1405]),
    ((35270435200,566658892799),3,1,4095,455,[3, 3, 5, 7, 11, 13],[209, 250, 614, 664, 965, 1069, 1420, 1784, 2239, 2315, 2770, 3134, 3485, 3589, 3890, 3940, 4304]),
    ((409597247488,4679801118719),8,0,4095,533,[3, 3, 5, 7, 13],[82, 467, 1000, 1070, 1252, 1637, 1720, 2105, 2287, 2357, 2890, 3275, 3457, 3527, 3925, 3995, 4177]),
    ((2914399510528,27047774650367),6,1,4095,517,[3, 3, 5, 7, 11, 13],[83, 223, 538, 1055, 1370, 1510, 1825, 2225, 2540, 2680, 2693, 2995, 3008, 3148, 3463, 3863, 4178])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_3520 (n : ℕ) (hr : n%4095=3520) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 3520 n (by decide) hr large [
    ((1612173,3832919),1,0,585,131,[3, 3, 5, 13],[16, 56, 146, 160, 250, 290, 380, 511, 601]),
    ((2141568,7862399),3,0,195,39,[3, 5, 13],[4, 14, 40, 79, 95, 134, 160, 170, 199]),
    ((6899200,9999359),4,0,105,35,[3, 5, 7],[25, 32, 67, 95, 130]),
    ((9011200,11750399),7,0,15,5,[3, 5],[4, 5, 10, 14, 19]),
    ((10780000,22014719),1,0,1365,350,[3, 5, 7, 13],[95, 445, 536, 550, 641, 991, 1096, 1355, 1460]),
    ((15228928,32497919),4,0,195,52,[3, 5, 13],[2, 7, 20, 67, 80, 85, 137, 145, 197]),
    ((26234208,102735359),2,0,1365,273,[3, 5, 7, 13],[268, 275, 548, 730, 905, 1003, 1178, 1360, 1633]),
    ((83826688,132088319),5,0,195,61,[3, 5, 13],[1, 10, 40, 101, 131, 140, 166, 170, 196]),
    ((123363328,173077631),6,0,117,37,[3, 3, 13],[5, 31, 59, 85, 122]),
    ((139708800,440294399),3,0,1365,315,[3, 5, 7, 13],[134, 274, 365, 589, 680, 820, 1135, 1184, 1499]),
    ((419747328,1819883519),4,0,1365,273,[3, 5, 7, 13],[67, 137, 340, 410, 592, 865, 977, 1250, 1432]),
    ((1233543168,5192328959),6,0,585,117,[3, 3, 5, 13],[5, 85, 148, 265, 293, 410, 473, 553, 590]),
    ((4416108928,13561067519),2,1,1365,322,[3, 5, 7, 11, 13],[25, 298, 620, 893, 935, 1075, 1208, 1348, 1390]),
    ((8771862528,34317803519),9,0,195,39,[3, 5, 13],[25, 35, 61, 100, 116, 155, 181, 191, 220]),
    ((15110903808,72120222719),5,0,4095,819,[3, 3, 5, 7, 13],[170, 296, 1115, 1171, 1990, 2116, 2935, 3446, 4265]),
    ((70100287488,290770421759),6,0,4095,882,[3, 3, 5, 7, 13],[85, 148, 995, 1058, 1723, 2605, 2633, 3515, 4180]),
    ((163621427200,976396861439),5,1,1365,245,[3, 5, 7, 11, 13],[151, 305, 515, 760, 851, 970, 1061, 1306, 1516]),
    ((763897103200,3574794263039),2,3,195,35,[3, 5, 11, 11, 11, 13],[25, 38, 55, 68, 103, 133, 155, 185, 220]),
    ((3419353907200,18128656465919),10,1,195,35,[3, 5, 11, 13],[10, 23, 40, 53, 88, 118, 140, 170, 205]),
    ((13827421415808,27047774650367),3,2,4095,819,[3, 3, 5, 7, 11, 11, 13],[179, 235, 1054, 1180, 1999, 2510, 3329, 3455, 4274])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_3580 (n : ℕ) (hr : n%4095=3580) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 3580 n (by decide) hr large [
    ((1612173,3424511),2,0,273,56,[3, 7, 13],[20, 55, 68, 124, 146, 202, 215, 250, 293]),
    ((2006488,3832919),1,0,585,151,[3, 3, 5, 13],[1, 71, 136, 170, 235, 305, 370, 521, 586]),
    ((3449952,5189183),1,1,63,18,[3, 3, 7, 11],[13, 31, 41, 59, 76]),
    ((4105728,17886959),2,0,585,108,[3, 3, 5, 13],[68, 85, 185, 293, 328, 410, 445, 553, 653]),
    ((13384800,102735359),2,0,1365,195,[3, 5, 7, 13],[20, 55, 68, 215, 250, 293, 328, 475, 488, 523, 670, 748, 943, 965, 1160, 1238, 1385]),
    ((62092800,440294399),3,0,1365,210,[3, 5, 7, 13],[10, 34, 125, 164, 244, 335, 374, 580, 619, 710, 790, 829, 920, 944, 1154, 1165, 1375]),
    ((158957568,1819883519),4,0,1365,168,[3, 5, 7, 13],[5, 17, 82, 122, 187, 290, 355, 395, 460, 472, 577, 745, 850, 992, 1097, 1265, 1370]),
    ((1753602048,17743864319),4,0,4095,558,[3, 3, 5, 7, 13],[17, 82, 395, 460, 577, 1097, 1655, 1720, 1837, 2215, 2357, 2735, 2852, 2917, 3475, 3995, 4112]),
    ((15333120000,240224624639),4,1,1365,150,[3, 5, 7, 11, 13],[17, 115, 160, 167, 290, 440, 472, 622, 745, 752, 797, 895, 1025, 1070, 1207, 1252, 1382]),
    ((233216755200,2342190090239),4,1,4095,585,[3, 3, 5, 7, 11, 13],[167, 472, 752, 797, 895, 1382, 1480, 1525, 1805, 2110, 2390, 2435, 3020, 3352, 3937, 3982, 4262]),
    ((1763701711200,16119871447679),2,2,4095,585,[3, 3, 5, 7, 11, 11, 13],[395, 433, 1018, 1070, 1448, 1630, 1655, 2033, 2215, 2708, 2890, 3268, 3293, 3475, 3853, 3905, 4490]),
    ((15388662693888,27047774650367),6,2,585,108,[3, 3, 5, 11, 11, 13],[23, 58, 140, 175, 283, 383, 400, 500, 608])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_3718 (n : ℕ) (hr : n%4095=3718) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 3718 n (by decide) hr large [
    ((1612173,3424511),2,0,273,49,[3, 7, 13],[10, 52, 101, 127, 143, 169, 218, 260, 283]),
    ((3143448,7154783),1,0,819,189,[3, 3, 7, 13],[20, 65, 254, 286, 475, 520, 650, 709, 839]),
    ((6899200,9999359),4,0,105,35,[3, 5, 7],[16, 41, 76, 86, 121]),
    ((9699712,14676479),3,0,273,83,[3, 7, 13],[5, 26, 109, 130, 187, 200, 208, 221, 278]),
    ((13799808,24216191),2,1,63,18,[3, 3, 7, 11],[13, 23, 41, 58, 76]),
    ((15228928,60662783),4,0,273,52,[3, 7, 13],[13, 65, 100, 104, 139, 191, 230, 247, 286]),
    ((36496768,143095679),3,0,819,161,[3, 3, 7, 13],[5, 130, 221, 382, 473, 481, 572, 733, 824]),
    ((89413632,591462143),4,0,819,126,[3, 3, 7, 13],[65, 191, 286, 412, 520, 646, 650, 776, 884]),
    ((534274048,994086911),6,0,273,77,[3, 7, 13],[25, 26, 103, 116, 130, 194, 208, 221, 298]),
    ((594880000,1819883519),4,0,1365,325,[3, 5, 7, 13],[191, 286, 611, 646, 776, 1066, 1196, 1231, 1556]),
    ((1165964800,4292870399),3,0,4095,910,[3, 3, 5, 7, 13],[382, 572, 1292, 1552, 2462, 2587, 3497, 3757, 4477]),
    ((3461742592,15999320063),8,0,273,49,[3, 7, 13],[29, 52, 94, 143, 169, 185, 211, 260, 302]),
    ((12875563008,38922024959),7,0,819,189,[3, 3, 7, 13],[65, 97, 286, 331, 461, 520, 650, 695, 884]),
    ((21470627200,132220408319),2,1,4095,710,[3, 3, 5, 7, 11, 13],[104, 814, 1399, 1724, 2309, 2704, 3289, 3614, 4199]),
    ((55741683712,317328979967),5,1,819,143,[3, 3, 7, 11, 13],[13, 104, 247, 338, 391, 482, 625, 716, 832]),
    ((242069757952,1279389855743),6,1,819,149,[3, 3, 7, 11, 13],[52, 169, 241, 358, 416, 533, 605, 722, 871]),
    ((1237387043200,7085657779199),3,2,1365,245,[3, 5, 7, 11, 11, 13],[37, 167, 247, 377, 622, 832, 947, 1157, 1402]),
    ((4775791820800,18737520721919),9,0,4095,910,[3, 3, 5, 7, 13],[788, 1048, 1768, 1958, 2678, 2938, 3848, 3973, 4883]),
    ((14179297656832,27047774650367),14,0,273,49,[3, 7, 13],[10, 52, 101, 127, 143, 169, 218, 260, 283])]
  · decide +kernel
  · decide +kernel

private theorem band_4095_3970 (n : ℕ) (hr : n%4095=3970) (large : 1612172<n) : n ∉ S := by
  apply catalog 4095 3970 n (by decide) hr large [
    ((1612173,5503679),2,0,315,63,[3, 3, 5, 7],[8, 10, 73, 80, 143, 190, 253, 260, 323]),
    ((4818528,22014719),1,0,1365,234,[3, 5, 7, 13],[170, 331, 370, 391, 461, 625, 695, 716, 755, 916, 1150, 1171, 1210, 1241, 1280, 1301, 1535]),
    ((18218200,214643519),1,0,4095,455,[3, 3, 5, 7, 13],[331, 461, 695, 916, 1150, 1280, 1735, 2081, 2536, 2666, 2900, 3121, 3355, 3485, 3940, 3971, 4426]),
    ((158957568,1819883519),4,0,1365,168,[3, 5, 7, 13],[160, 212, 265, 317, 485, 590, 667, 772, 797, 902, 940, 1045, 1070, 1175, 1252, 1357, 1525]),
    ((1165964800,17743864319),4,0,4095,455,[3, 3, 5, 7, 13],[160, 317, 772, 902, 1357, 1577, 1955, 2032, 2162, 2410, 2540, 2617, 2995, 3215, 3670, 3800, 4255]),
    ((14576047200,132220408319),2,1,4095,585,[3, 3, 5, 7, 11, 13],[265, 328, 590, 653, 1175, 1238, 1318, 1903, 2200, 2228, 2785, 2813, 3110, 3695, 3775, 3838, 4360]),
    ((74621747200,1167660748799),7,0,4095,455,[3, 3, 5, 7, 13],[20, 254, 475, 709, 839, 1294, 1325, 1780, 1910, 2144, 2365, 2599, 2729, 3184, 3530, 3985, 4115]),
    ((1116523724800,18737520721919),9,0,4095,440,[3, 3, 5, 7, 13],[5, 445, 536, 796, 1201, 1355, 1615, 1706, 2020, 2111, 2371, 2525, 2930, 3190, 3281, 3721, 4100]),
    ((14034980044800,27047774650367),12,0,1365,195,[3, 5, 7, 13],[25, 67, 145, 340, 467, 662, 740, 782, 922, 935, 977, 1055, 1117, 1195, 1237, 1250, 1390])]
  · decide +kernel
  · decide +kernel

theorem class_4095 (n : ℕ) (large : 1612172<n) (mem : n%4095 ∈ [76, 91, 706, 745, 820, 850, 1198, 1240, 1315, 1456, 1651, 1708, 1963, 2038, 2110, 2155, 2215, 2260, 2605, 2806, 2821, 3073, 3118, 3475, 3520, 3580, 3718, 3970]) : n ∉ S := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact band_4095_76 n h large
  · exact band_4095_91 n h large
  · exact band_4095_706 n h large
  · exact band_4095_745 n h large
  · exact band_4095_820 n h large
  · exact band_4095_850 n h large
  · exact band_4095_1198 n h large
  · exact band_4095_1240 n h large
  · exact band_4095_1315 n h large
  · exact band_4095_1456 n h large
  · exact band_4095_1651 n h large
  · exact band_4095_1708 n h large
  · exact band_4095_1963 n h large
  · exact band_4095_2038 n h large
  · exact band_4095_2110 n h large
  · exact band_4095_2155 n h large
  · exact band_4095_2215 n h large
  · exact band_4095_2260 n h large
  · exact band_4095_2605 n h large
  · exact band_4095_2806 n h large
  · exact band_4095_2821 n h large
  · exact band_4095_3073 n h large
  · exact band_4095_3118 n h large
  · exact band_4095_3475 n h large
  · exact band_4095_3520 n h large
  · exact band_4095_3580 n h large
  · exact band_4095_3718 n h large
  · exact band_4095_3970 n h large

end PracticalQuadratic

namespace PracticalQuadratic

/-- Number of distinct certified residues in one period. -/
theorem covered_residue_count : ((List.range 4095).filter (fun n =>
    decide (n%63 ∈ [36]) ||
    decide (n%105 ∈ [31]) ||
    decide (n%315 ∈ [0, 1, 45, 63, 70, 90, 108, 126, 171, 175, 211, 216]) ||
    decide (n%585 ∈ [0, 31, 36, 115, 135, 171, 180, 225, 261, 270, 351, 405, 486, 495, 511, 531, 576]) ||
    decide (n%819 ∈ [0, 49, 63, 108, 153, 171, 234, 252, 297, 342, 378, 405, 468, 486, 504, 612, 693, 738, 756]) ||
    decide (n%1365 ∈ [1, 10, 70, 106, 115, 301, 316, 325, 400, 421, 505, 511, 535, 595, 616, 700, 715, 910, 925, 946, 1015, 1051, 1120, 1135, 1141, 1246, 1261, 1330]) ||
    decide (n%4095 ∈ [76, 91, 706, 745, 820, 850, 1198, 1240, 1315, 1456, 1651, 1708, 1963, 2038, 2110, 2155, 2215, 2260, 2605, 2806, 2821, 3073, 3118, 3475, 3520, 3580, 3718, 3970]))).length=441 := by decide +kernel

end PracticalQuadratic

namespace OMA.R_oeis_a373616_R1_H2_R1
open OMA.S_oeis_a373616

/-- The remaining integers congruent to 0 modulo three. -/
def H1 : Prop := ∀ n ∈ S, n%3=0 → 
  n%63 ∉ [36] → 
  n%315 ∉ [0, 45, 63, 90, 108, 126, 171, 216] → 
  n%585 ∉ [0, 36, 135, 171, 180, 225, 261, 270, 351, 405, 486, 495, 531, 576] → 
  n%819 ∉ [0, 63, 108, 153, 171, 234, 252, 297, 342, 378, 405, 468, 486, 504, 612, 693, 738, 756] → n ≤ 1612172

/-- The remaining integers congruent to 1 modulo three. -/
def H2 : Prop := ∀ n ∈ S, n%3=1 → 
  n%105 ∉ [31] → 
  n%315 ∉ [1, 70, 175, 211] → 
  n%585 ∉ [31, 115, 511] → 
  n%819 ∉ [49] → 
  n%1365 ∉ [1, 10, 70, 106, 115, 301, 316, 325, 400, 421, 505, 511, 535, 595, 616, 700, 715, 910, 925, 946, 1015, 1051, 1120, 1135, 1141, 1246, 1261, 1330] → 
  n%4095 ∉ [76, 91, 706, 745, 820, 850, 1198, 1240, 1315, 1456, 1651, 1708, 1963, 2038, 2110, 2155, 2215, 2260, 2605, 2806, 2821, 3073, 3118, 3475, 3520, 3580, 3718, 3970] → n ≤ 1612172

/-- The remaining integers congruent to 2 modulo three. -/
def H3 : Prop := ∀ n ∈ S, n%3=2 → n ≤ 1612172

theorem main : H1 → H2 → H3 → OMA.R_oeis_a373616_R1.H2 := by
  intro h₀ h₁ h₂ n exc
  by_contra! large
  have phase : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases phase with cl|cl|cl
  · by_cases c63 : n%63 ∈ [36]
    · exact PracticalQuadratic.class_63 n large (c63) exc
    by_cases c315 : n%315 ∈ [0, 45, 63, 90, 108, 126, 171, 216]
    · exact PracticalQuadratic.class_315 n large ((show ([0, 45, 63, 90, 108, 126, 171, 216] : List ℕ) ⊆ [0, 1, 45, 63, 70, 90, 108, 126, 171, 175, 211, 216] by decide) c315) exc
    by_cases c585 : n%585 ∈ [0, 36, 135, 171, 180, 225, 261, 270, 351, 405, 486, 495, 531, 576]
    · exact PracticalQuadratic.class_585 n large ((show ([0, 36, 135, 171, 180, 225, 261, 270, 351, 405, 486, 495, 531, 576] : List ℕ) ⊆ [0, 31, 36, 115, 135, 171, 180, 225, 261, 270, 351, 405, 486, 495, 511, 531, 576] by decide) c585) exc
    by_cases c819 : n%819 ∈ [0, 63, 108, 153, 171, 234, 252, 297, 342, 378, 405, 468, 486, 504, 612, 693, 738, 756]
    · exact PracticalQuadratic.class_819 n large ((show ([0, 63, 108, 153, 171, 234, 252, 297, 342, 378, 405, 468, 486, 504, 612, 693, 738, 756] : List ℕ) ⊆ [0, 49, 63, 108, 153, 171, 234, 252, 297, 342, 378, 405, 468, 486, 504, 612, 693, 738, 756] by decide) c819) exc
    exact large.not_ge (h₀ n exc cl c63 c315 c585 c819)
  · by_cases c105 : n%105 ∈ [31]
    · exact PracticalQuadratic.class_105 n large (c105) exc
    by_cases c315 : n%315 ∈ [1, 70, 175, 211]
    · exact PracticalQuadratic.class_315 n large ((show ([1, 70, 175, 211] : List ℕ) ⊆ [0, 1, 45, 63, 70, 90, 108, 126, 171, 175, 211, 216] by decide) c315) exc
    by_cases c585 : n%585 ∈ [31, 115, 511]
    · exact PracticalQuadratic.class_585 n large ((show ([31, 115, 511] : List ℕ) ⊆ [0, 31, 36, 115, 135, 171, 180, 225, 261, 270, 351, 405, 486, 495, 511, 531, 576] by decide) c585) exc
    by_cases c819 : n%819 ∈ [49]
    · exact PracticalQuadratic.class_819 n large ((show ([49] : List ℕ) ⊆ [0, 49, 63, 108, 153, 171, 234, 252, 297, 342, 378, 405, 468, 486, 504, 612, 693, 738, 756] by decide) c819) exc
    by_cases c1365 : n%1365 ∈ [1, 10, 70, 106, 115, 301, 316, 325, 400, 421, 505, 511, 535, 595, 616, 700, 715, 910, 925, 946, 1015, 1051, 1120, 1135, 1141, 1246, 1261, 1330]
    · exact PracticalQuadratic.class_1365 n large (c1365) exc
    by_cases c4095 : n%4095 ∈ [76, 91, 706, 745, 820, 850, 1198, 1240, 1315, 1456, 1651, 1708, 1963, 2038, 2110, 2155, 2215, 2260, 2605, 2806, 2821, 3073, 3118, 3475, 3520, 3580, 3718, 3970]
    · exact PracticalQuadratic.class_4095 n large (c4095) exc
    exact large.not_ge (h₁ n exc cl c105 c315 c585 c819 c1365 c4095)
  · exact large.not_ge (h₂ n exc cl)

end OMA.R_oeis_a373616_R1_H2_R1

