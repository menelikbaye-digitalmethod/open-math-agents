import OMAStatements.S_oeis_a373611

/-!
# Practical numbers plus nonagonal numbers

The exceptional set has natural density zero. In addition, two residue classes
have explicit unconditional tails. The assertion that 325808 is the last
exception remains open.

For an even index the nonagonal number is Q(u)=u(14u−5). This permutes
residues modulo powers of two. For a suitable odd D, a preimage modulo D and
a large divisor sum of D give practical remainders after multiplying D by
powers of two. A finite group of fresh primes with many preimages supplies
such a D for at least a fifth of residue classes, independently of any
previously chosen modulus. Repeating gives the density claim.

The explicit tails instead use powers of two and seven and four preimages
modulo fifteen. They are independent of the asymptotic sieve.

Conjecture: Somu and Tran, Journal of Integer Sequences 27 (2024), 24.5.1,
https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.html .
-/

/- The complete-divisor and product lemmas are adapted from @timzbinden08-afk,
proofs/oeis-a373421.R1.H2.R1.H1.lean, under the upstream Apache-2.0 license.
Margenstern's product lemma is also Lemma 4 in Somu and Tran (2024). -/
namespace PracticalNonagonal
open OMA.S_oeis_a373611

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


end PracticalNonagonal

namespace PracticalNonagonal
open OMA.S_oeis_a373611

theorem cast_index (M u : ℕ) : ((u*(14*u-5) : ℕ) : ZMod M) = (u:ZMod M)*(14*u-5) := by
  cases u with
  | zero => simp
  | succ u =>
    have large : 5 ≤ 14*(u+1) := by omega
    push_cast [Nat.cast_sub large]
    ring

/-- Every target is attained modulo any power of two. -/
theorem root_two (a n : ℕ) : ∃ u : ℕ, u*(14*u-5) ≡ n [MOD 2^a] := by
  let M := 2^a
  have : NeZero M := ⟨by dsimp [M]; positivity⟩
  let f (x : ZMod M) := x*(14*x-5)
  have inj : Function.Injective f := by
    intro x y eq
    let z : ℤ := 14*((x+y).val:ℤ)-5
    have cop : IsCoprime z 2 := ⟨1,3-7*((x+y).val:ℤ),by dsimp [z]; ring⟩
    have unit := (ZMod.coe_int_isUnit_iff_isCoprime z M).mpr
      (show IsCoprime z (M:ℤ) by dsimp [M]; exact_mod_cast cop.pow_right (n:=a)).symm
    have cz : (z : ZMod M)=14*(x+y)-5 := by dsimp [z]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [cz] at unit
    apply unit.mul_left_cancel
    dsimp [f] at eq
    linear_combination eq
  obtain ⟨x,eq⟩ := Finite.surjective_of_injective inj (n : ZMod M)
  refine ⟨x.val,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  change ((x.val*(14*x.val-5):ℕ) : ZMod M)=n
  simpa only [cast_index,ZMod.natCast_zmod_val] using eq


/-- Every target is attained modulo any power of seven. -/
theorem root_seven (a n : ℕ) : ∃ u : ℕ, u*(14*u-5) ≡ n [MOD 7^a] := by
  let M := 7^a
  have : NeZero M := ⟨by dsimp [M]; positivity⟩
  let f (x : ZMod M) := x*(14*x-5)
  have inj : Function.Injective f := by
    intro x y eq
    let z : ℤ := 14*((x+y).val:ℤ)-5
    have cop : IsCoprime z 7 := ⟨4,3-8*((x+y).val:ℤ),by dsimp [z]; ring⟩
    have unit := (ZMod.coe_int_isUnit_iff_isCoprime z M).mpr
      (show IsCoprime z (M:ℤ) by dsimp [M]; exact_mod_cast cop.pow_right (n:=a)).symm
    have cz : (z : ZMod M)=14*(x+y)-5 := by dsimp [z]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [cz] at unit
    apply unit.mul_left_cancel
    dsimp [f] at eq
    linear_combination eq
  obtain ⟨x,eq⟩ := Finite.surjective_of_injective inj (n : ZMod M)
  refine ⟨x.val,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  change ((x.val*(14*x.val-5):ℕ) : ZMod M)=n
  simpa only [cast_index,ZMod.natCast_zmod_val] using eq


/-- Two local roots give a single reduced index modulo the product. -/
theorem combine_roots (A B u v n : ℕ) [NeZero (A*B)] (cop : A.Coprime B)
    (uRoot : u*(14*u-5) ≡ n [MOD A]) (vRoot : v*(14*v-5) ≡ n [MOD B]) :
    ∃ k < A*B, k*(14*k-5) ≡ n [MOD A*B] := by
  let e := ZMod.chineseRemainder cop
  let x := e.symm ((u:ZMod A),(v:ZMod B))
  refine ⟨x.val,ZMod.val_lt x,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  rw [cast_index,ZMod.natCast_zmod_val]
  apply e.injective
  simp only [map_mul,map_sub,map_ofNat,map_natCast,x,e.apply_symm_apply]
  apply Prod.ext
  · change (u:ZMod A)*(14*u-5)=n
    simpa only [cast_index] using (ZMod.natCast_eq_natCast_iff ..).mpr uRoot
  · change (v:ZMod B)*(14*v-5)=n
    simpa only [cast_index] using (ZMod.natCast_eq_natCast_iff ..).mpr vRoot

theorem even_index (x : ℕ) : polygonal (2*x)=x*(14*x-5) := by
  unfold polygonal
  rw [show 7*(2*x)=14*x by ring, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0<2)]

end PracticalNonagonal

namespace PracticalNonagonal
open OMA.S_oeis_a373611

/-- One odd divisor with a large enough divisor sum and a polynomial preimage
is sufficient to represent every large integer in the same residue class. -/
theorem abundant_progression (D : ℕ) (pos : 0 < D) (odd : Nat.Coprime 2 D)
    (abundant : 56*D ≤ ∑ d ∈ D.divisors, d) (n : ℕ)
    (large : (14*D^2)*4^D ≤ n) (v : ℕ) (root : v*(14*v-5) ≡ n [MOD D]) :
    IsRepresentable n := by
  let C := 14*D^2
  let a := Nat.log 4 (n/C)
  have cp : 0<C := by dsimp [C]; positivity
  have L : 4^D ≤ n/C := (Nat.le_div_iff_mul_le cp).mpr (by simpa only [C,Nat.mul_comm] using large)
  have le := Nat.le_log_of_pow_le (by decide : 1<4) L
  change D ≤ a at le
  have qp : 0 < n/C := (pow_pos (by decide : 0<4) D).trans_le L
  have low := (Nat.le_div_iff_mul_le cp).mp (Nat.pow_log_le_self 4 qp.ne')
  have high := (Nat.div_lt_iff_lt_mul cp).mp (Nat.lt_pow_succ_log_self (by decide : 1<4) (n/C))
  change 4^a*C ≤ n at low
  change n < 4^(a+1)*C at high
  let t := 2^a*D
  have tp : 0<t := by dsimp [t]; positivity
  have sc : 4^a=(2^a)^2 := by rw [← pow_mul, Nat.mul_comm a 2, pow_mul]; rfl
  rw [sc] at low
  rw [pow_succ,sc] at high
  have tlo : 14*t^2 ≤ n := by dsimp [t,C] at *; nlinarith only [low]
  have thi : n ≤ 56*t^2 := by dsimp [t,C] at *; nlinarith only [high]
  obtain ⟨u,hu⟩ := root_two a n
  let : NeZero (2^a*D) := ⟨tp.ne'⟩
  obtain ⟨k,kl,kh⟩ := combine_roots (2^a) D u v n (odd.pow_left a) hu root
  change k < t at kl
  have ss := Nat.pow_lt_pow_left kl (by decide : 2≠0)
  have klow : k*(14*k-5)<n := by
    have weak := Nat.mul_le_mul_left k (Nat.sub_le (14*k) 5)
    nlinarith only [ss,tlo,weak]
  obtain ⟨y,hy⟩ := (Nat.modEq_iff_dvd' klow.le).mp kh
  have eq : t*y+k*(14*k-5)=n := by change n-k*(14*k-5)=t*y at hy; omega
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
  have tsig : 56*t ≤ ∑ d ∈ t.divisors,d := by dsimp [t]; nlinarith only [big,dilate]
  have product := Nat.mul_le_mul_left t tsig
  have bound : y ≤ ∑ d ∈ t.divisors,d := Nat.le_of_mul_le_mul_left (by nlinarith only [eq,thi,product,Nat.zero_le (k*(14*k-5))]) tp
  exact ⟨t*y,2*k,practical_mul pract yp (by omega),by rwa [even_index]⟩

end PracticalNonagonal

namespace PracticalNonagonal
open OMA.S_oeis_a373611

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

end PracticalNonagonal

namespace PracticalNonagonal
open OMA.S_oeis_a373611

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
theorem roots_for_product (s : Finset ℕ) (n : ℕ) (prime : ∀ p ∈ s, Nat.Prime p)
    (roots : ∀ p ∈ s, ∃ u : ℕ, u*(14*u-5) ≡ n [MOD p]) :
    ∃ k : ℕ, k*(14*k-5) ≡ n [MOD ∏ p ∈ s,p] := by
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
    obtain ⟨w,_,hit⟩ := combine_roots p M v k n cop hv hk
    exact ⟨w,by rwa [Finset.prod_insert fresh]⟩

end PracticalNonagonal

namespace PracticalNonagonal
open OMA.S_oeis_a373611

/-- At least two fifths of all residues modulo a prime p ≥ 5 have two
distinct roots of the even-index nonagonal polynomial, including a simple root. -/
theorem good_classes {p : ℕ} [Fact p.Prime] (hp : 29 ≤ p) :
    ∃ good : Finset (ZMod p), 2*p ≤ 5*good.card ∧
      ∀ v ∈ good, ∃ r s : ZMod p, r≠s ∧ r*(14*r-5)=v ∧ s*(14*s-5)=v ∧ 28*r-5≠0 := by
  classical
  let I := Fin ((p-1)/2)
  let j (i : I) := i.val+1
  let root (z : ZMod p) := (5+z)/28
  let f (r : ZMod p) := r*(14*r-5)
  let value (i : I) := f (root (j i : ZMod p))
  have unit (x : ℕ) (pos : 0 < x) (small : x < p) : (x : ZMod p) ≠ 0 :=
    fun h => small.not_ge (Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff ..).mp h))
  have two : (2 : ZMod p) ≠ 0 := unit 2 (by decide) (by omega)
  have six : (28:ZMod p) ≠ 0 := unit 28 (by decide) (by omega)
  have jpos (i : I) : 0 < j i := Nat.succ_pos _
  have jb (i : I) : 2*j i < p := by
    have := i.isLt; dsimp [j]; omega
  have jnz (i : I) : (j i : ZMod p) ≠ 0 := unit _ (jpos _) (by have := jb i; omega)
  have key (z : ZMod p) : 56*f (root z)=z^2-25 := by
    dsimp [f,root]; field_simp; ring
  have paired (z : ZMod p) : f (root z)=f (root (-z)) := by
    dsimp [f,root]; field_simp; ring
  have separatedRoots (i : I) : root (j i : ZMod p) ≠ root (-(j i : ZMod p)) := by
    intro e
    have addEq := (div_left_inj' six).mp e
    have opp : (j i : ZMod p) = -(j i : ZMod p) := add_left_cancel addEq
    exact (mul_ne_zero two (jnz i)) (by linear_combination opp)
  have inj : Function.Injective value := by
    intro i k eq
    have e := congrArg (fun t : ZMod p => 56*t) eq
    change 56*f (root (j i : ZMod p))=56*f (root (j k : ZMod p)) at e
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
    refine ⟨root (j i : ZMod p),root (-(j i : ZMod p)),separatedRoots i,rfl,(paired _).symm,?_⟩
    have slope (z : ZMod p) : 28*root z-5=z := by dsimp [root]; field_simp; ring
    rw [slope]; exact jnz i

end PracticalNonagonal

namespace PracticalNonagonal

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
theorem block_score (s : Finset ℕ) (prime : ∀ p ∈ s, p.Prime ∧ 29 ≤ p)
    (weight : 280 ≤ ∑ p ∈ s, 1/(p:ℝ)) :
    ∃ good : Finset (ZMod (∏ p ∈ s,p)), (∏ p ∈ s,p) ≤ 5*good.card ∧
      ∀ x ∈ good, ∃ T ⊆ s, 56 ≤ ∑ p ∈ T, 1/(p:ℝ) ∧
        ∀ p ∈ T, ∃ u : ℕ, u*(14*u-5) ≡ x.val [MOD p] := by
  classical
  let M := ∏ p ∈ s,p
  have mp : 0 < M := Finset.prod_pos (fun p hp => (prime p hp).1.pos)
  let : NeZero M := ⟨mp.ne'⟩
  have per (p : ℕ) : ∃ A : Finset (ZMod p), p ∈ s →
      2*p ≤ 5*A.card ∧ ∀ v ∈ A, ∃ u : ℕ, ((u*(14*u-5):ℕ):ZMod p)=v := by
    by_cases hp : p ∈ s
    · have props := prime p hp
      let : Fact p.Prime := ⟨props.1⟩
      obtain ⟨A,ac,cover⟩ := good_classes props.2
      refine ⟨A,fun _ => ⟨ac,?_⟩⟩
      intro v hv
      obtain ⟨r,_,_,hr,_⟩ := cover v hv
      exact ⟨r.val,by rwa [cast_index,ZMod.natCast_zmod_val]⟩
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
  obtain ⟨G,card,big⟩ := many_above W (by change 280 ≤ W at weight; linarith) f small total
  refine ⟨G,by rwa [ZMod.card] at card,?_⟩
  intro x hx
  refine ⟨T x,Finset.filter_subset ..,?_,?_⟩
  · have := big x hx
    change 280 ≤ W at weight; change 56 ≤ f x; linarith
  · intro p hp
    obtain ⟨mem,inside⟩ := Finset.mem_filter.mp hp
    obtain ⟨u,res⟩ := (ha p mem).2 _ inside
    exact ⟨u,(ZMod.natCast_eq_natCast_iff ..).mp res⟩

end PracticalNonagonal

namespace PracticalNonagonal
open OMA.S_oeis_a373611

/-- Independently of an earlier modulus, a block of fresh primes rules out
at least a fifth of all residue classes as large exceptional integers. -/
theorem block_sieve (R : ℕ) (rp : 0<R) :
    ∃ M C : ℕ, ∃ bad : Finset (ZMod M), 0<M ∧ R.Coprime M ∧
      5*bad.card ≤ 4*M ∧ ∀ n : ℕ, C ≤ n → ¬ IsRepresentable n → (n:ZMod M) ∈ bad := by
  classical
  obtain ⟨s,hs,mass⟩ := large_prime_block (max (R+1) 29) 560
  have prime (p : ℕ) (hp : p ∈ s) := (hs p hp).1
  have high (p : ℕ) (hp : p ∈ s) : 29 ≤ p := (le_max_right ..).trans (hs p hp).2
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
  have enough : 280 ≤ ∑ p ∈ s, 1/(p:ℝ) := by convert mass using 1; norm_num
  obtain ⟨G,card,cover⟩ := block_score s (fun p h => ⟨prime p h,high p h⟩) enough
  change M ≤ 5*G.card at card
  refine ⟨M,14*M^2*4^M,Gᶜ,mp,safe,?_,?_⟩
  · rw [Finset.card_compl,ZMod.card]; omega
  · intro n large fail
    apply Finset.mem_compl.mpr
    intro inside
    obtain ⟨T,sub,weight,lifts⟩ := cover (n:ZMod M) inside
    let D := ∏ p ∈ T,p
    have dp : 0<D := Finset.prod_pos fun p h => (prime p (sub h)).pos
    have selected (p : ℕ) (h : p ∈ T) : p ∣ D := Finset.dvd_prod_of_mem id h
    have divides : D ∣ M := Finset.prod_dvd_prod_of_subset T s id sub
    have le := Nat.le_of_dvd mp divides
    have odd : Nat.Coprime 2 D := Nat.Coprime.prod_right (fun p h =>
      (Nat.coprime_primes Nat.prime_two (prime p (sub h))).mpr (by have := high p (sub h); omega))
    have sig := reciprocal_divisors D dp T selected
    have gain := mul_le_mul_of_nonneg_left weight (by positivity : (0:ℝ)≤D)
    have abundance : 56*D ≤ ∑ d ∈ D.divisors,d := by
      exact_mod_cast (show (56:ℝ)*D ≤ (↑(∑ d ∈ D.divisors,d):ℝ) by linarith)
    obtain ⟨u,root⟩ := roots_for_product T n (fun p h => prime p (sub h)) (fun p h => by
      obtain ⟨k,hit⟩ := lifts p h
      rw [ZMod.val_natCast] at hit
      exact ⟨k,hit.trans ((Nat.mod_modEq ..).of_dvd ((selected p h).trans divides))⟩)
    apply fail (abundant_progression D dp odd abundance n _ u root)
    apply le_trans _ large
    gcongr
    decide

end PracticalNonagonal

namespace PracticalNonagonal
open OMA.S_oeis_a373611
open Classical

/-- A finite sieve of k disjoint prime blocks confines every sufficiently large exception
to at most (4/5)^k of the residue classes of a single modulus. -/
theorem sieve_modulus (k : ℕ) : ∃ M C : ℕ, ∃ bad : Finset (ZMod M),
    0 < M ∧ 5^k*bad.card ≤ 4^k*M ∧
    ∀ n : ℕ, C ≤ n → ¬ IsRepresentable n → (n : ZMod M) ∈ bad := by
  classical
  induction k with
  | zero =>
    exact ⟨1,0,Finset.univ,by decide,by simp,fun _ _ _ => Finset.mem_univ _⟩
  | succ k ih =>
    obtain ⟨M,C,bad,Mpos,bound,covers⟩ := ih
    obtain ⟨P,D,other,positive,cop,count,coverOther⟩ := block_sieve M Mpos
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
    5^k*(((Finset.range x).filter (fun n => ¬ IsRepresentable n)).card) ≤ 4^k*x+B := by
  classical
  obtain ⟨M,C,bad,Mpos,bound,covers⟩ := sieve_modulus k
  let : NeZero M := ⟨Mpos.ne'⟩
  refine ⟨5^k*(C+bad.card),?_⟩
  intro x
  let A := (Finset.range x).filter (fun n => ¬ IsRepresentable n)
  let early := A.filter (fun n => n < C)
  let late := A.filter (fun n => ¬ n < C)
  have total : (((Finset.range x).filter (fun n => ¬ IsRepresentable n)).card)=early.card+late.card := by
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
theorem exception_fraction (d : ℕ) : ∃ N : ℕ, ∀ x : ℕ, N ≤ x → d*(((Finset.range x).filter (fun n => ¬ IsRepresentable n)).card) ≤ x := by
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
  obtain ⟨B,h⟩ := sieve_count k
  refine ⟨d*B,?_⟩
  intro x large
  apply Nat.le_of_mul_le_mul_left (c:=5^k) _ (by positivity)
  calc
    5^k*(d*(((Finset.range x).filter (fun n => ¬ IsRepresentable n)).card)) = d*(5^k*(((Finset.range x).filter (fun n => ¬ IsRepresentable n)).card)) := by ring
    _ ≤ d*(4^k*x+B) := Nat.mul_le_mul_left d (h x)
    _ ≤ (d*4^k+1)*x := by rw [Nat.mul_add,Nat.add_mul,one_mul,mul_assoc]; omega
    _ ≤ _ := Nat.mul_le_mul_right x gap

/-- The exceptional set in A373611 has natural density zero. Here the
numerator counts exceptions in [0,x). -/
theorem exceptions_density_zero : Filter.Tendsto
    (fun x : ℕ => ((((Finset.range x).filter (fun n => ¬ IsRepresentable n)).card) : ℝ)/(x : ℝ)) Filter.atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε pos
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  have threshold : 1 < (d : ℝ)*ε := (div_lt_iff₀ pos).mp hd
  obtain ⟨N,h⟩ := exception_fraction d
  refine ⟨max N 1,?_⟩
  intro x hx
  have positive : 0 < x := (le_max_right ..).trans hx
  have xreal : (0 : ℝ) < x := by exact_mod_cast positive
  have dreal : (0 : ℝ) < d := (lt_trans (one_div_pos.mpr pos) hd)
  have limBound : (d : ℝ)*(((Finset.range x).filter (fun n => ¬ IsRepresentable n)).card) ≤ x := by
    exact_mod_cast h x ((le_max_left ..).trans hx)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ xreal).mpr
  apply lt_of_mul_lt_mul_left (a:=(d : ℝ)) _ dreal.le
  calc
    (d : ℝ)*(((Finset.range x).filter (fun n => ¬ IsRepresentable n)).card) ≤ x := limBound
    _ < ((d : ℝ)*ε)*x := by simpa using mul_lt_mul_of_pos_right threshold xreal
    _ = _ := by ring

end PracticalNonagonal

namespace PracticalNonagonal
open OMA.S_oeis_a373611

/-- The exact divisor sum of a seed with prime factors 2, 3, 5 and 7. -/
theorem seed_sigma (a b : ℕ) :
    (∑ d ∈ (15*(2^a*7^b)).divisors,d)=
      24*(∑ j ∈ Finset.range (a+1),2^j)*(∑ j ∈ Finset.range (b+1),7^j) := by
  have cop : Nat.Coprime 15 (2^a*7^b) :=
    ((by decide : Nat.Coprime 15 2).pow_right a).mul_right ((by decide : Nat.Coprime 15 7).pow_right b)
  rw [Nat.Coprime.sum_divisors_mul cop,Nat.Coprime.sum_divisors_mul
    (Nat.Coprime.pow a b (by decide : Nat.Coprime 2 7)),
    Nat.sum_divisors_prime_pow Nat.prime_two,Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7),
    show (∑ d ∈ Nat.divisors 15,d)=24 by decide]; ring

theorem seed_practical (a b : ℕ) (ha : 3 ≤ a) : IsPractical (15*(2^a*7^b)) := by
  have H : 8 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) ha
  have ext {v q : ℕ} (pr : IsPractical v) (qpos : 0<q) (le : q≤v+1) : IsPractical (v*q) := by
    have self := Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self _ pr.1.ne')
    exact practical_mul pr qpos (by omega)
  have initial := ext (practical_two_pow a) (by decide : 0<3) (by omega)
  have next := ext initial (by decide : 0<5) (by omega)
  have seed : IsPractical (15*2^a) := by convert next using 1; ring
  induction b with
  | zero => simpa using seed
  | succ b ih =>
    rw [pow_succ,show 15*(2^a*(7^b*7))=(15*(2^a*7^b))*7 by ring]
    apply ext ih (by decide)
    have := Nat.le_mul_of_pos_right (2^a) (show 0<7^b by positivity)
    omega

/-- An arithmetically certified seed rescales by any power of sixteen;
the four residue roots have exactly the same spacing after rescaling. -/
theorem window (a b s W r L h n : ℕ) (ha : 3≤a) (shape : 2^a*7^b=s)
    (sig : (∑ d ∈ (15*s).divisors,d)=W) (cl : n%15=r)
    (net : ∀ u : ZMod 15, ∃ j : Fin L,
      (u+j.val*(s:ZMod 15))*(14*(u+j.val*(s:ZMod 15))-5)=(r:ZMod 15))
    (low : 14*(L*s)^2*256^h≤n) (high : n≤15*s*W*256^h) : IsRepresentable n := by
  let z := 16^h
  have zp : 0<z := by dsimp [z]; positivity
  have unit : (z:ZMod 15)=1 := by
    dsimp [z]; rw [Nat.cast_pow,show ((16:ℕ):ZMod 15)=1 by decide,one_pow]
  have zz : z^2=256^h := by dsimp [z]; rw [←pow_mul,Nat.mul_comm h 2,pow_mul]; rfl
  let t := 2^(a+4*h)*7^b
  have tp : 0<t := by dsimp [t]; positivity
  have factor : t=z*s := by dsimp [t,z]; rw [pow_add,pow_mul,←shape]; ring
  let : NeZero (2^(a+4*h)*7^b) := ⟨tp.ne'⟩
  obtain ⟨i,hi⟩ := root_two (a+4*h) n
  obtain ⟨v,hv⟩ := root_seven b n
  obtain ⟨u,ul,ur⟩ := combine_roots _ _ i v n (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 7)) hi hv
  change u<t at ul
  obtain ⟨j,hit⟩ := net (u:ZMod 15)
  let x := u+j.val*t
  have short : x<L*t := by
    have le := Nat.mul_le_mul_right t (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at le; dsimp [x]; omega
  have lv : 14*(L*t)^2 ≤ n := by rw [factor]; rw [←zz] at low; convert low using 1; ring
  have sq := Nat.pow_lt_pow_left short (by decide : 2≠0)
  have below : x*(14*x-5)<n := by
    have w := Nat.mul_le_mul_left x (Nat.sub_le (14*x) 5)
    nlinarith only [sq,lv,w]
  have cop : Nat.Coprime 15 t := ((by decide : Nat.Coprime 15 2).pow_right _).mul_right
    ((by decide : Nat.Coprime 15 7).pow_right _)
  have root : x*(14*x-5) ≡ n [MOD 15*t] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    constructor
    · apply (ZMod.natCast_eq_natCast_iff ..).mp
      have eq : (n:ZMod 15)=r := by rw [←cl,ZMod.natCast_mod]
      rw [cast_index,eq]
      have tx : (t:ZMod 15)=s := by rw [factor,Nat.cast_mul,unit,one_mul]
      simpa only [x,Nat.cast_add,Nat.cast_mul,tx] using hit
    · apply (ZMod.natCast_eq_natCast_iff ..).mp
      have old := (ZMod.natCast_eq_natCast_iff ..).mpr ur
      change ((u*(14*u-5):ℕ):ZMod t)=n at old
      rw [cast_index] at old ⊢
      simpa only [x,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero] using old
  obtain ⟨y,eq⟩ := (Nat.modEq_iff_dvd' below.le).mp root
  have E : 15*t*y+x*(14*x-5)=n := by omega
  have yp : 0<y := by
    cases y with
    | zero => exact (below.ne (by simpa using E)).elim
    | succ y => exact Nat.succ_pos _
  have pr : IsPractical (15*t) := seed_practical _ b (by omega)
  have spos : 0<s := by rw [←shape]; positivity
  have H := sigma_mul_lower z (15*s) zp (by positivity)
  rw [sig,show z*(15*s)=15*t by rw [factor]; ring] at H
  have bound : n ≤ (15*t)*(∑ d ∈ (15*t).divisors,d) := by
    calc
      n ≤ 15*s*W*256^h := high
      _ = 15*t*(z*W) := by rw [factor,←zz]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ H
  have yle := Nat.le_of_mul_le_mul_left (le_trans (by omega : 15*t*y ≤ n) bound) (by positivity : 0<15*t)
  exact ⟨15*t*y,2*x,practical_mul pr yp (by omega),by rwa [even_index]⟩

end PracticalNonagonal

namespace PracticalNonagonal
open OMA.S_oeis_a373611

private theorem annulus (A n : ℕ) (apos : 0<A) (large : A≤n) :
    ∃ h : ℕ, A*256^h≤n ∧ n < (256*A)*256^h := by
  let h := Nat.log 256 (n/A)
  have q : 0<n/A := Nat.div_pos large apos
  have L := Nat.pow_log_le_self 256 q.ne'
  have U := Nat.lt_pow_succ_log_self (by decide : 1<256) (n/A)
  refine ⟨h,?_,?_⟩
  · simpa [h,Nat.mul_comm] using (Nat.le_div_iff_mul_le apos).mp L
  · have B := (Nat.div_lt_iff_lt_mul apos).mp U
    change n < 256^(h+1)*A at B
    rw [pow_succ] at B
    convert B using 1; ring

theorem cover_6 (n : ℕ) (large : 203190981953060864 ≤ n) (cl : n%15=6) : IsRepresentable n := by
  obtain ⟨h,lo,hi⟩ := annulus 203190981953060864 n (by decide) large
  by_cases H0 : n ≤ 248681683291668480*256^h
  · apply window 10 5 17210368 963301824 6 7 h n (by decide) (by decide) _ cl
    · decide +kernel
    · change 203190981953060864*256^h ≤ n; omega
    · change n ≤ 248681683291668480*256^h; omega
    · rw [show 17210368=2^10*7^5 by decide,seed_sigma]; decide
  by_cases H1 : n ≤ 574264940626944000*256^h
  · apply window 5 7 26353376 1452729600 6 5 h n (by decide) (by decide) _ cl
    · decide +kernel
    · change 243075149309081600*256^h ≤ n; omega
    · change n ≤ 574264940626944000*256^h; omega
    · rw [show 26353376=2^5*7^7 by decide,seed_sigma]; decide
  by_cases H2 : n ≤ 1299763659081646080*256^h
  · apply window 14 4 39337984 2202728808 6 5 h n (by decide) (by decide) _ cl
    · decide +kernel
    · change 541616944814489600*256^h ≤ n; omega
    · change n ≤ 1299763659081646080*256^h; omega
    · rw [show 39337984=2^14*7^4 by decide,seed_sigma]; decide
  by_cases H3 : n ≤ 2837267596129075200*256^h
  · apply window 23 1 58720256 3221225280 6 5 h n (by decide) (by decide) _ cl
    · decide +kernel
    · change 1206823962646937600*256^h ≤ n; omega
    · change n ≤ 2837267596129075200*256^h; omega
    · rw [show 58720256=2^23*7^1 by decide,seed_sigma]; decide
  by_cases H4 : n ≤ 3242591707547566080*256^h
  · apply window 26 0 67108864 3221225448 6 5 h n (by decide) (by decide) _ cl
    · decide +kernel
    · change 1576259869579673600*256^h ≤ n; omega
    · change n ≤ 3242591707547566080*256^h; omega
    · rw [show 67108864=2^26*7^0 by decide,seed_sigma]; decide
  by_cases H5 : n ≤ 6923083924698802560*256^h
  · apply window 4 8 92236816 5003847144 6 5 h n (by decide) (by decide) _ cl
    · decide +kernel
    · change 2977670579036249600*256^h ≤ n; omega
    · change n ≤ 6923083924698802560*256^h; omega
    · rw [show 92236816=2^4*7^8 by decide,seed_sigma]; decide
  by_cases H6 : n ≤ 15922430942324981760*256^h
  · apply window 13 5 137682944 7709708736 6 5 h n (by decide) (by decide) _ cl
    · decide +kernel
    · change 6634807573977497600*256^h ≤ n; omega
    · change n ≤ 15922430942324981760*256^h; omega
    · rw [show 137682944=2^13*7^5 by decide,seed_sigma]; decide
  by_cases H7 : n ≤ 35377178230590013440*256^h
  · apply window 22 2 205520896 11475614376 6 5 h n (by decide) (by decide) _ cl
    · decide +kernel
    · change 14783593542424985600*256^h ≤ n; omega
    · change n ≤ 35377178230590013440*256^h; omega
    · rw [show 205520896=2^22*7^2 by decide,seed_sigma]; decide
  by_cases H8 : n ≤ 51881467610671349760*256^h
  · apply window 28 0 268435456 12884901864 6 5 h n (by decide) (by decide) _ cl
    · decide +kernel
    · change 25220157913274777600*256^h ≤ n; omega
    · change n ≤ 51881467610671349760*256^h; omega
    · rw [show 268435456=2^28*7^0 by decide,seed_sigma]; decide
  apply window 6 8 368947264 20499631848 6 5 h n (by decide) (by decide) _ cl
  · decide +kernel
  · change 47642729264579993600*256^h ≤ n; omega
  · change n ≤ 113449246249902958080*256^h; omega
  · rw [show 368947264=2^6*7^8 by decide,seed_sigma]; decide

theorem cover_9 (n : ℕ) (large : 50797745488265216 ≤ n) (cl : n%15=9) : IsRepresentable n := by
  obtain ⟨h,lo,hi⟩ := annulus 50797745488265216 n (by decide) large
  by_cases H0 : n ≤ 62140049342300160*256^h
  · apply window 9 5 8605184 481415616 9 7 h n (by decide) (by decide) _ cl
    · decide +kernel
    · change 50797745488265216*256^h ≤ n; omega
    · change n ≤ 62140049342300160*256^h; omega
    · rw [show 8605184=2^9*7^5 by decide,seed_sigma]; decide
  by_cases H1 : n ≤ 141287406027264000*256^h
  · apply window 4 7 13176688 714835200 9 5 h n (by decide) (by decide) _ cl
    · decide +kernel
    · change 60768787327270400*256^h ≤ n; omega
    · change n ≤ 141287406027264000*256^h; omega
    · rw [show 13176688=2^4*7^7 by decide,seed_sigma]; decide
  by_cases H2 : n ≤ 324930998058024960*256^h
  · apply window 13 4 19668992 1101330792 9 5 h n (by decide) (by decide) _ cl
    · decide +kernel
    · change 135404236203622400*256^h ≤ n; omega
    · change n ≤ 324930998058024960*256^h; omega
    · rw [show 19668992=2^13*7^4 by decide,seed_sigma]; decide
  by_cases H3 : n ≤ 709316856753684480*256^h
  · apply window 22 1 29360128 1610612544 9 5 h n (by decide) (by decide) _ cl
    · decide +kernel
    · change 301705990661734400*256^h ≤ n; omega
    · change n ≤ 709316856753684480*256^h; omega
    · rw [show 29360128=2^22*7^1 by decide,seed_sigma]; decide
  by_cases H4 : n ≤ 810647920847093760*256^h
  · apply window 25 0 33554432 1610612712 9 5 h n (by decide) (by decide) _ cl
    · decide +kernel
    · change 394064967394918400*256^h ≤ n; omega
    · change n ≤ 810647920847093760*256^h; omega
    · rw [show 33554432=2^25*7^0 by decide,seed_sigma]; decide
  by_cases H5 : n ≤ 1674939659201323200*256^h
  · apply window 3 8 46118408 2421216360 9 5 h n (by decide) (by decide) _ cl
    · decide +kernel
    · change 744417644759062400*256^h ≤ n; omega
    · change n ≤ 1674939659201323200*256^h; omega
    · rw [show 46118408=2^3*7^8 by decide,seed_sigma]; decide
  by_cases H6 : n ≤ 3980364763736309760*256^h
  · apply window 12 5 68841472 3854619072 9 5 h n (by decide) (by decide) _ cl
    · decide +kernel
    · change 1658701893494374400*256^h ≤ n; omega
    · change n ≤ 3980364763736309760*256^h; omega
    · rw [show 68841472=2^12*7^5 by decide,seed_sigma]; decide
  by_cases H7 : n ≤ 8844293503325306880*256^h
  · apply window 21 2 102760448 5737806504 9 5 h n (by decide) (by decide) _ cl
    · decide +kernel
    · change 3695898385606246400*256^h ≤ n; omega
    · change n ≤ 8844293503325306880*256^h; omega
    · rw [show 102760448=2^21*7^2 by decide,seed_sigma]; decide
  by_cases H8 : n ≤ 12970366878508646400*256^h
  · apply window 27 0 134217728 6442450920 9 5 h n (by decide) (by decide) _ cl
    · decide +kernel
    · change 6305039478318694400*256^h ≤ n; omega
    · change n ≤ 12970366878508646400*256^h; omega
    · rw [show 134217728=2^27*7^0 by decide,seed_sigma]; decide
  apply window 5 8 184473632 10169108712 9 5 h n (by decide) (by decide) _ cl
  · decide +kernel
  · change 11910682316144998400*256^h ≤ n; omega
  · change n ≤ 28138986274582229760*256^h; omega
  · rw [show 184473632=2^5*7^8 by decide,seed_sigma]; decide

end PracticalNonagonal

namespace OMA.R_oeis_a373611_R2
open OMA.S_oeis_a373611

/-- The endpoint certificate, also addressed separately in PR #89297. -/
def H1 : Prop := ¬ IsRepresentable 325808

/-- The bounded intervals below the two explicit tails. -/
def H2 : Prop := ∀ n : ℕ, 325808 < n →
  ((n%15=6 ∧ n<203190981953060864) ∨ (n%15=9 ∧ n<50797745488265216)) → IsRepresentable n

/-- The remaining thirteen residue classes. -/
def H3 : Prop := ∀ n : ℕ, 325808 < n → n%15≠6 → n%15≠9 → IsRepresentable n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a373611.main := by
  intro endpoint bounded rest
  refine ⟨⟨by decide,endpoint⟩,?_⟩
  intro n exc
  by_contra! large
  apply exc.2
  by_cases six : n%15=6
  · by_cases threshold : 203190981953060864 ≤ n
    · exact PracticalNonagonal.cover_6 n threshold six
    · exact bounded n large (Or.inl ⟨six,by omega⟩)
  by_cases nine : n%15=9
  · by_cases threshold : 50797745488265216 ≤ n
    · exact PracticalNonagonal.cover_9 n threshold nine
    · exact bounded n large (Or.inr ⟨nine,by omega⟩)
  exact rest n large six nine

end OMA.R_oeis_a373611_R2
