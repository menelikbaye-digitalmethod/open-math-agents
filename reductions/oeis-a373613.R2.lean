import OMAStatements.S_oeis_a373613

/-!
# Sums of practical numbers and ordinary decagonal numbers

The exceptional set has natural density zero. Beyond the proposed largest exception
13,613,213, the whole classes 7 and 10 modulo 15 are represented. The bound on the
other classes remains a hypothesis.

For Q(k)=4k²-3k, a simple root modulo q lifts through every q^b, and Q permutes
the residues modulo 2^a. A second split prime p shortens a representative modulo
p*2^a*q^b. Overlapping multiplicative scales give eventual coverage. At least
4/25 of the residue classes are removed by each pair of distinct primes; the
Chinese remainder theorem then forces the exceptional density to zero.

Source: Somu and Tran, Journal of Integer Sequences 27 (2024), 24.5.1,
https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.html .
-/

/- The complete-divisor and product lemmas are adapted from @timzbinden08-afk,
proofs/oeis-a373421.R1.H2.R1.H1.lean, under the upstream Apache-2.0 license.
Margenstern's product lemma is also Lemma 4 in Somu and Tran (2024). -/
namespace PracticalDecagonal
open OMA.S_oeis_a373613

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

/-- Multiples of 16 have divisor sum at least 31/16 times themselves. -/
theorem abundant_base (d : ℕ) (hd : 0 < d) (multiple : 16 ∣ d) :
    31*d ≤ 16*(∑ u ∈ d.divisors, u) := by
  obtain ⟨k,rfl⟩ := multiple
  rw [Nat.mul_comm 16 k] at *
  have hk : 0 < k := by omega
  have H := sigma_mul_lower k 16 hk (by decide)
  rw [show (∑ x ∈ Nat.divisors 16, x)=31 by decide] at H
  omega

theorem practical_smooth (q a b : ℕ) (qpos : 0 < q) (small : q ≤ 2^a) :
    IsPractical (2^a*q^b) := by
  induction b with
  | zero => simpa using practical_two_pow a
  | succ b ih =>
    rw [pow_succ,←Nat.mul_assoc]
    apply practical_mul ih qpos
    have bound := small.trans (Nat.le_mul_of_pos_right (2^a) (pow_pos qpos b))
    have H := Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self _ ih.1.ne')
    omega

end PracticalDecagonal

namespace PracticalDecagonal

/-- Double a positive distance until it lies in the middle third of a cycle. -/
private theorem grow_distance (p d : ℕ) (pos : 0<d) (bounded : 3*d≤2*p) :
    ∃ k : ℕ, p ≤ 3*(2^k*d) ∧ 3*(2^k*d) ≤ 2*p := by
  by_cases ready : p≤3*d
  · exact ⟨0,by simpa using ready,by simpa using bounded⟩
  · obtain ⟨k,low,high⟩ := grow_distance p (2*d) (by omega) (by omega)
    exact ⟨k+1, by simpa only [pow_succ,Nat.mul_assoc] using low,
      by simpa only [pow_succ,Nat.mul_assoc] using high⟩
termination_by p-d
decreasing_by omega

/-- For every nonzero residue difference a power of two brings the two residues
to a cyclic separation of at least one third of their modulus. -/
theorem separated (p d : ℕ) (pos : 0 < d) (hp : d < p) :
    ∃ k : ℕ, p ≤ 3*((2^k*d)%p) ∧ 3*((2^k*d)%p) ≤ 2*p := by
  by_cases small : 3*d≤2*p
  · obtain ⟨k,lo,hi⟩ := grow_distance p d pos small
    have h : 2^k*d < p := by omega
    exact ⟨k,by rwa [Nat.mod_eq_of_lt h],by rwa [Nat.mod_eq_of_lt h]⟩
  · obtain ⟨k,lo,hi⟩ := grow_distance p (p-d) (by omega) (by omega)
    let D := 2^k*(p-d)
    have dp : 0 < D ∧ D<p := by dsimp [D]; omega
    have E : 2^k*d+D=2^k*p := by dsimp [D]; rw [← Nat.mul_add]; congr 1; omega
    have dvd : p ∣ 2^k*d+D := E ▸ dvd_mul_left _ _
    have modulo := Nat.mod_eq_zero_of_dvd dvd
    rw [Nat.add_mod,Nat.mod_eq_of_lt dp.2] at modulo
    have u := Nat.mod_lt (2^k*d) (by omega : 0<p)
    have eq : (2^k*d)%p + D=p := by
      have rem := Nat.mod_add_div ((2^k*d)%p+D) p
      have bound : ((2^k*d)%p+D)/p = 1 := by
        have lt : ((2^k*d)%p+D)/p < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
        have ne : ((2^k*d)%p+D)/p ≠ 0 := by
          intro hz; rw [hz,Nat.mul_zero,modulo] at rem; omega
        exact Nat.le_antisymm (Nat.le_of_lt_succ lt) (Nat.one_le_iff_ne_zero.mpr ne)
      rw [bound,Nat.mul_one,modulo] at rem
      omega
    exact ⟨k,by change p≤3*D at lo; change 3*D≤2*p at hi; omega,
      by change p≤3*D at lo; change 3*D≤2*p at hi; omega⟩

/-- For a centered difference, one of the two lift indices is reached within
two thirds of the full period. -/
theorem choose_lift {p : ℕ} [Fact p.Prime] (u t : ℕ) (ht : (t:ZMod p) ≠ 0) (r s : ZMod p)
    (lo : p ≤ 3*((r-s)/(t:ZMod p)).val) (hi : 3*((r-s)/(t:ZMod p)).val ≤ 2*p) :
    ∃ j : ℕ, 3*(j+1) ≤ 2*p ∧ ((u+j*t : ℕ) : ZMod p) ∈ ({r,s} : Set (ZMod p)) := by
  let x := (r-u)/(t:ZMod p)
  let y := (s-u)/(t:ZMod p)
  have E : x-y=(r-s)/(t:ZMod p) := by dsimp [x,y]; ring
  rw [← E] at lo hi
  have pp : p.Prime := Fact.out
  have pp0 := pp.pos
  have nz : x-y ≠ 0 := by intro eq; rw [eq,ZMod.val_zero] at lo; omega
  have : NeZero (x-y) := ⟨nz⟩
  have get (z : ZMod p) : ((u+((z-u)/(t:ZMod p)).val*t : ℕ) : ZMod p)=z := by
    push_cast
    rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ ht]
    ring
  have xa := ZMod.val_lt x
  have ya := ZMod.val_lt y
  rcases le_total y.val x.val with h|h
  · rw [ZMod.val_sub h] at lo hi
    exact ⟨y.val,by omega,by rw [show ((u+y.val*t : ℕ) : ZMod p)=s from get s]; simp⟩
  · have rev := ZMod.val_sub h
    rw [show y-x= -(x-y) by abel,ZMod.val_neg_of_ne_zero] at rev
    have sa := ZMod.val_lt (x-y)
    exact ⟨x.val,by omega,by rw [show ((u+x.val*t : ℕ) : ZMod p)=r from get r]; simp⟩

end PracticalDecagonal

namespace PracticalDecagonal

/-- Within any prescribed divisibility class of exponents there are two distinct
2-q-smooth integers whose ratio is at most 33/32. -/
theorem near_scales {q : ℕ} (prime : q.Prime) (odd : q ≠ 2) (m : ℕ) (hm : 0 < m) :
    ∃ a b c d : ℕ, 2^(m*a)*q^(m*b) < 2^(m*c)*q^(m*d) ∧
      32*(2^(m*c)*q^(m*d)) ≤ 33*(2^(m*a)*q^(m*b)) := by
  have qpos := prime.pos
  let B : ℕ := 2^m
  let C : ℕ → ℕ := fun i => q^(m*i)
  let e (i : ℕ) := Nat.log B (C i)
  let D (i : ℕ) := B^(e i)
  have bpos : 1<B := by dsimp [B]; exact one_lt_pow₀ (by decide) hm.ne'
  have cpos (i : ℕ) : 0<C i := by dsimp [C]; positivity
  have dpos (i : ℕ) : 0<D i := by dsimp [D]; positivity
  have low (i : ℕ) : D i ≤ C i := Nat.pow_log_le_self _ (cpos i).ne'
  have top (i : ℕ) : C i < B*D i := by
    simpa [D,e,pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self bpos (C i)
  let slot (i : ℕ) : Fin (32*B) := ⟨32*C i / D i, (Nat.div_lt_iff_lt_mul (dpos i)).mpr
    (by simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left (top i) (by decide : 0<32))⟩
  obtain ⟨i,j,different,heq⟩ := Finite.exists_ne_map_eq_of_infinite slot
  have bucket : 32*C i / D i = 32*C j / D j := congrArg Fin.val heq
  have close (x y : ℕ) (same : 32*C x/D x = 32*C y/D y) :
      32*(D y*C x) ≤ 33*(D x*C y) := by
    let q := 32*C y/D y
    have U : 32*C x < (q+1)*D x := (Nat.div_lt_iff_lt_mul (dpos x)).mp (by dsimp [q]; omega)
    have L : q*D y ≤ 32*C y := Nat.div_mul_le_self .. 
    have U' := Nat.mul_le_mul_left (D y) U.le
    have L' := Nat.mul_le_mul_left (D x) L
    have L'' := Nat.mul_le_mul_left (D x) (low y)
    nlinarith only [U',L',L'']
  have calcD (x : ℕ) : D x=2^(m*e x) := (pow_mul ..).symm
  have distinct : D i*C j ≠ D j*C i := by
    intro eq
    have fact (h k : ℕ) : (2^h*q^k : ℕ).factorization q=k := by
      rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        Nat.Prime.factorization_pow prime]
      have np : ¬q ∣ 2^h := fun bad => (fun d => odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d)) (prime.dvd_of_dvd_pow bad)
      rw [Nat.factorization_eq_zero_of_not_dvd np, Nat.zero_add,Finsupp.single_eq_same]
    rw [calcD,calcD] at eq
    have h := congrArg (fun n : ℕ => n.factorization q) eq
    change (2^(m*e i)*q^(m*j) : ℕ).factorization q = (2^(m*e j)*q^(m*i) : ℕ).factorization q at h
    simp only [fact] at h
    exact different (Nat.eq_of_mul_eq_mul_left hm h.symm)
  rcases lt_or_gt_of_ne distinct with smaller|larger
  · exact ⟨e i,j,e j,i,by simpa only [calcD,C] using smaller,
      by simpa only [calcD,C] using close i j bucket⟩
  · exact ⟨e j,i,e i,j,by simpa only [calcD,C] using larger,
      by simpa only [calcD,C] using close j i bucket.symm⟩


/-- Once the intervals spanned by consecutive product lengths overlap, these
two generators give a uniform multiplicative approximation from below. -/
theorem bracket (D U V : ℕ) (hD : 0 < D) (small : V < U) (vlarge : 1 < V)
    (close : 32*U ≤ 33*V) : ∃ N, ∀ X : ℕ, N ≤ X →
    ∃ i j : ℕ, D*(U^i*V^j) ≤ X ∧ 32*X ≤ 33*(D*(U^i*V^j)) := by
  have vp : 0<V := by omega
  have up : 0<U := by omega
  have spread (k : ℕ) : (V+k)*V^k ≤ V*U^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,pow_succ]
      have A : (V+(k+1))*V ≤ (V+k)*U := by
        calc
          (V+(k+1))*V ≤ (V+k)*(V+1) := by nlinarith
          _ ≤ _ := Nat.mul_le_mul_left _ small
      calc
        (V+(k+1))*(V^k*V) = ((V+(k+1))*V)*V^k := by ring
        _ ≤ ((V+k)*U)*V^k := Nat.mul_le_mul_right _ A
        _ = ((V+k)*V^k)*U := by ring
        _ ≤ (V*U^k)*U := Nat.mul_le_mul_right _ ih
        _ = _ := by ring
  refine ⟨D*V^(V^2),?_⟩
  intro X large
  let L := Nat.log V (X/D)
  have e : V^(V^2) ≤ X/D := (Nat.le_div_iff_mul_le hD).mpr (by simpa only [Nat.mul_comm] using large)
  have xd : X/D ≠ 0 := by have : 0 < V^(V^2) := Nat.pow_pos vp; omega
  have Llarge : V^2 ≤ L := (Nat.le_log_iff_pow_le vlarge xd).mpr e
  have down : D*V^L ≤ X := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hD).mp (Nat.pow_log_le_self V xd)
  have upper : X < D*V^(L+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_pow_succ_log_self vlarge _)
  have span : V^(L+1) ≤ U^L := by
    apply Nat.le_of_mul_le_mul_left (c:=V)
    · have A : V^2*V^L ≤ (V+L)*V^L := Nat.mul_le_mul_right _ (by omega)
      calc
        V*V^(L+1) = V^2*V^L := by ring
        _ ≤ _ := A.trans (spread L)
    · exact vp
  let val (k : ℕ) := D*(U^k*V^(L-k))
  have above : X < val L := by
    simpa only [val,Nat.sub_self,pow_zero,mul_one] using lt_of_lt_of_le upper (Nat.mul_le_mul_left D span)
  have exists' : ∃ k : ℕ, X < val k := ⟨L,above⟩
  let k := Nat.find exists'
  have hk : X < val k := Nat.find_spec exists'
  have bound : k ≤ L := Nat.find_min' exists' above
  have kn : k ≠ 0 := by
    intro zero
    rw [zero] at hk
    simp only [val,pow_zero,one_mul,Nat.sub_zero] at hk
    omega
  let j := k-1
  have prev : val j ≤ X := Nat.le_of_not_gt (Nat.find_min exists' (by change k-1<k; omega))
  have identity : V*val k = U*val j := by
    have K : k=j+1 := by dsimp [j]; omega
    have J : L-j=(L-k)+1 := by dsimp [j]; omega
    dsimp only [val]
    rw [J,pow_succ,show U^k=U^j*U by rw [K,pow_succ]]
    ring
  refine ⟨j,L-j,prev,?_⟩
  change 32*X ≤ 33*val j
  apply Nat.le_of_mul_le_mul_left (c:=V)
  · calc
      V*(32*X) ≤ V*(32*val k) := Nat.mul_le_mul_left V (Nat.mul_le_mul_left 32 hk.le)
      _ = 32*(V*val k) := by ring
      _ = (32*U)*val j := by rw [identity]; ring
      _ ≤ (33*V)*val j := Nat.mul_le_mul_right _ close
      _ = _ := by ring
  · exact vp

end PracticalDecagonal

namespace PracticalDecagonal

/-- Lift a simple decagonal root modulo an odd prime to every positive power,
retaining its original residue. -/
theorem lift_simple {q : ℕ} [Fact q.Prime] (n : ℕ) (r : ZMod q)
    (root : r*(4*r-3)=n) (simple : 8*r-3≠0) (b : ℕ) :
    ∃ u : ℤ, (u : ZMod q)=r ∧ (q : ℤ)^(b+1) ∣ u*(4*u-3)-n := by
  induction b with
  | zero =>
    refine ⟨(r.val : ℤ),by simp,?_⟩
    rw [pow_one,←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_zmod_val,root,sub_self]
  | succ b ih =>
    obtain ⟨u,same,c,err⟩ := ih
    let L : ℤ := (q : ℤ)^(b+1)
    change u*(4*u-3)-n = L*c at err
    have zeroL : (L : ZMod q)=0 := by
      simp [L, pow_succ]
    let slope : ℤ := 8*u-3
    have unit : (slope : ZMod q)≠0 := by
      dsimp [slope]; push_cast; rwa [same]
    let k := (-(c : ZMod q)/(slope : ZMod q)).val
    have step : (k : ZMod q)*(slope : ZMod q) = -c := by
      dsimp [k]; rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ unit]
    have vanish : (q : ℤ) ∣ c + (k:ℤ)*slope + 4*L*(k:ℤ)^2 := by
      rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [step,zeroL]; ring
    obtain ⟨v,hv⟩ := vanish
    refine ⟨u+L*k,by push_cast; rw [zeroL,zero_mul,add_zero,same],v,?_⟩
    rw [pow_succ (q:ℤ) (b+1)]
    change (u+L*k)*(4*(u+L*k)-3)-n=(L*q)*v
    calc
      _ = (u*(4*u-3)-n)+L*((k:ℤ)*slope+4*L*(k:ℤ)^2) := by dsimp [slope]; ring
      _ = L*(c+(k:ℤ)*slope+4*L*(k:ℤ)^2) := by rw [err]; ring
      _ = _ := by rw [hv]; ring

theorem cast_index (M u : ℕ) : ((u*(4*u-3) : ℕ) : ZMod M) = (u:ZMod M)*(4*u-3) := by
  cases u with
  | zero => simp
  | succ u =>
    have large : 3 ≤ 4*(u+1) := by omega
    push_cast [Nat.cast_sub large]
    ring

/-- Every target is attained modulo any power of two. -/
theorem root_two (a n : ℕ) : ∃ u : ℕ, u*(4*u-3) ≡ n [MOD 2^a] := by
  let M := 2^a
  have : NeZero M := ⟨by dsimp [M]; positivity⟩
  let f (x : ZMod M) := x*(4*x-3)
  have inj : Function.Injective f := by
    intro x y eq
    let z : ℤ := 4*((x+y).val:ℤ)-3
    have cop : IsCoprime z 2 := ⟨-1,2*((x+y).val:ℤ)-1,by dsimp [z]; ring⟩
    have unit := (ZMod.coe_int_isUnit_iff_isCoprime z M).mpr
      (show IsCoprime z (M:ℤ) by dsimp [M]; exact_mod_cast cop.pow_right (n:=a)).symm
    have cz : (z : ZMod M)=4*(x+y)-3 := by dsimp [z]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [cz] at unit
    apply unit.mul_left_cancel
    dsimp [f] at eq
    linear_combination eq
  obtain ⟨x,eq⟩ := Finite.surjective_of_injective inj (n : ZMod M)
  refine ⟨x.val,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  change ((x.val*(4*x.val-3):ℕ) : ZMod M)=n
  simpa only [cast_index,ZMod.natCast_zmod_val] using eq

/-- A single simple root modulo q yields a short index congruence at any
scale 2^a*q^b. -/
theorem root_smooth {q : ℕ} [Fact q.Prime] (odd : q ≠ 2) (r : ZMod q) (a b n : ℕ)
    (root : r*(4*r-3)=n) (simple : 8*r-3≠0) :
    ∃ u < 2^a*q^b, u*(4*u-3) ≡ n [MOD 2^a*q^b] := by
  have prime : q.Prime := Fact.out
  let A := 2^a
  let B := q^b
  let : NeZero B := ⟨(pow_pos prime.pos b).ne'⟩
  have cp : A.Coprime B := Nat.Coprime.pow _ _ ((Nat.coprime_primes Nat.prime_two prime).mpr odd.symm)
  have pos : 0 < A*B := Nat.mul_pos (by dsimp [A]; positivity) (pow_pos prime.pos _)
  let : NeZero (A*B) := ⟨pos.ne'⟩
  obtain ⟨u,hu⟩ := root_two a n
  obtain ⟨v,_,hv⟩ := lift_simple n r root simple b
  have sub : (q:ℤ)^b ∣ (q:ℤ)^(b+1) := pow_dvd_pow _ (by omega)
  have dv : (B:ℤ) ∣ v*(4*v-3)-n := by dsimp [B]; exact_mod_cast sub.trans hv
  have eqB := (ZMod.intCast_zmod_eq_zero_iff_dvd _ B).mpr dv
  push_cast at eqB
  let e := ZMod.chineseRemainder cp
  let x := e.symm ((u:ZMod A),(v:ZMod B))
  refine ⟨x.val,ZMod.val_lt x,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  change ((x.val*(4*x.val-3):ℕ) : ZMod (A*B))=n
  rw [cast_index,ZMod.natCast_zmod_val]
  apply e.injective
  simp only [map_mul,map_sub,map_ofNat,map_natCast,x,e.apply_symm_apply]
  apply Prod.ext
  · change (u:ZMod A)*(4*u-3)=n
    simpa only [cast_index] using (ZMod.natCast_eq_natCast_iff ..).mpr hu
  · change (v:ZMod B)*(4*v-3)=n
    exact sub_eq_zero.mp eqB

end PracticalDecagonal

namespace PracticalDecagonal
open OMA.S_oeis_a373613

/-- A pair of well-separated roots modulo p supplies a short enough decagonal
index whenever the 2-q-smooth scale lies in the specified interval. -/
theorem prime_window {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (odd : q ≠ 2) (h : ZMod q) (r s : ZMod p) (a b n : ℕ)
    (hr : r*(4*r-3)=n) (hs : s*(4*s-3)=n)
    (qroot : h*(4*h-3)=n) (simple : 8*h-3≠0)
    (ha : q ≤ 2^a) (hp : p≤2^a*q^b) (hd : 16 ∣ 2^a*q^b)
    (unit : ((2^a*q^b : ℕ) : ZMod p)≠0)
    (lo : p ≤ 3*((r-s)/((2^a*q^b : ℕ) : ZMod p)).val)
    (hi : 3*((r-s)/((2^a*q^b : ℕ) : ZMod p)).val ≤ 2*p)
    (low : 16*(p*(2^a*q^b))^2 ≤ 9*n)
    (high : 16*n ≤ 31*(p*(2^a*q^b))^2) : ∃ z k : ℕ, IsPractical z ∧ n=z+k*(4*k-3) := by
  have Q : q.Prime := Fact.out
  have qpos := Q.pos
  let t := 2^a*q^b
  have ht : 0<t := by dsimp [t]; positivity
  have pp : p.Prime := Fact.out
  have pp0 := pp.pos
  have dt : 0<p*t := Nat.mul_pos pp0 ht
  obtain ⟨u,ul,root⟩ := root_smooth odd h a b n qroot simple
  change u<t at ul
  obtain ⟨j,jl,belongs⟩ := choose_lift u t unit r s lo hi
  let v := u+j*t
  have vlt : v < (j+1)*t := by dsimp [v]; rw [Nat.add_mul]; omega
  have short : 3*v < 2*(p*t) := by
    calc
      3*v < 3*((j+1)*t) := Nat.mul_lt_mul_of_pos_left vlt (by decide)
      _ = (3*(j+1))*t := by ring
      _ ≤ (2*p)*t := Nat.mul_le_mul_right t jl
      _ = _ := by ring
  have square := Nat.pow_lt_pow_left short (by decide : 2≠0)
  change 16*(p*t)^2 ≤ 9*n at low
  have below : (v*(4*v-3))<n := by
    have le : v*(4*v-3) ≤ v*(4*v) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    nlinarith only [le,low,square]
  have cop : p.Coprime t := pp.coprime_iff_not_dvd.mpr (fun d =>
    unit (by simpa only [Nat.cast_zero] using
      (ZMod.natCast_eq_natCast_iff t 0 p).mpr (Nat.modEq_zero_iff_dvd.mpr d)))
  have equiv : (v*(4*v-3)) ≡ n [MOD p*t] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    constructor
    · apply (ZMod.natCast_eq_natCast_iff ..).mp
      rw [cast_index]
      rcases Set.mem_insert_iff.mp belongs with V|V
      · simpa only [show (v:ZMod p)=r from V] using hr
      · simpa only [show (v:ZMod p)=s from V] using hs
    · apply (ZMod.natCast_eq_natCast_iff ..).mp
      have old := (ZMod.natCast_eq_natCast_iff ..).mpr root
      change ((u*(4*u-3) : ℕ) : ZMod t) = n at old
      rw [cast_index] at old ⊢
      simpa only [v,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero] using old
  obtain ⟨w,H⟩ := (Nat.modEq_iff_dvd' below.le).mp equiv
  have E : p*t*w+(v*(4*v-3))=n := by omega
  have wpos : 0<w := by
    cases w with
    | zero => exact (below.ne (by simpa using E)).elim
    | succ w => exact Nat.succ_pos _
  have practical := practical_smooth q a b qpos ha
  have sig : t ≤ ∑ d ∈ t.divisors,d := Finset.single_le_sum (f:=fun i : ℕ => i)
    (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ ht.ne')
  have core : IsPractical (p*t) := by
    rw [Nat.mul_comm]; exact practical_mul practical pp0 (by change p≤t at hp; omega)
  have sigma := abundant_base (p*t) dt (dvd_mul_of_dvd_right hd p)
  change 16*n ≤ 31*(p*t)^2 at high
  have product := Nat.mul_le_mul_left (p*t) sigma
  have cover : n ≤ p*t*(∑ d ∈ (p*t).divisors,d) := by nlinarith only [high,product]
  have wle := Nat.le_of_mul_le_mul_left (le_trans (by omega : p*t*w≤n) cover) dt
  exact ⟨p*t*w,v,practical_mul core wpos (by omega),E.symm⟩

private theorem two_unit {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) : (2:ZMod p)≠0 := by
  intro eq
  have d := (ZMod.natCast_eq_zero_iff 2 p).mp eq
  have := Nat.le_of_dvd (by decide : 0 < 2) d
  omega

/-- Set the cyclic separation of the two roots without constraining the
other prime q used to generate the scales. -/
theorem centered_seed {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (q : ℕ) (d : ZMod p) (hd : d≠0) :
    ∃ A : ℕ, q ≤ 2^A ∧ p ≤ 2^A ∧ 16 ∣ 2^A ∧
      p ≤ 3*(d/(2^A : ZMod p)).val ∧ 3*(d/(2^A : ZMod p)).val ≤ 2*p := by
  have two := two_unit hp
  let m := p+q+4
  let w := d/(2^m : ZMod p)
  have nz : w≠0 := div_ne_zero hd (pow_ne_zero _ two)
  have pos : 0 < w.val := by
    by_contra! e
    have ze : w.val=0 := by omega
    apply nz
    rw [← w.natCast_zmod_val,ze,Nat.cast_zero]
  obtain ⟨k,lo,hi⟩ := separated p w.val pos (ZMod.val_lt w)
  let K := (p-2)*k
  have ex : K+k=(p-1)*k := by
    dsimp [K]; rw [show p-1=(p-2)+1 by omega, Nat.add_mul, Nat.one_mul]
  have inv : (2:ZMod p)^K*2^k=1 := by
    rw [← pow_add,ex,pow_mul,ZMod.pow_card_sub_one_eq_one two,one_pow]
  have changeScale : d/(2^(m+K):ZMod p)=2^k*w := by
    rw [pow_add]
    apply (div_eq_iff (mul_ne_zero (pow_ne_zero _ two) (pow_ne_zero _ two))).mpr
    have recov : w*2^m=d := div_mul_cancel₀ _ (pow_ne_zero _ two)
    calc
      d = w*2^m*((2:ZMod p)^K*2^k) := by rw [inv,mul_one,recov]
      _ = _ := by ring
  have castD : ((2^k*w.val:ℕ):ZMod p) = 2^k*w := by push_cast; rw [ZMod.natCast_zmod_val]
  have valD := congrArg ZMod.val castD
  rw [ZMod.val_natCast] at valD
  have bound := (m+K).lt_two_pow_self
  refine ⟨m+K,?_,?_,?_,?_,?_⟩
  · dsimp [m] at bound ⊢; omega
  · dsimp [m] at bound ⊢; omega
  · exact (show (2:ℕ)^4=16 by decide) ▸ pow_dvd_pow 2 (by dsimp [m]; omega)
  · rwa [changeScale,←valD]
  · rwa [changeScale,←valD]

/-- Two prescribed splitting primes suffice: one root is lifted along the
smooth scales, and the two roots modulo p keep the final index short. -/
theorem eventually_two_primes {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : 5 ≤ p) (hq : 5 ≤ q) (distinct : q ≠ p) (r s : ZMod p) (h : ZMod q)
    (different : r ≠ s) (roots : r*(4*r-3)=s*(4*s-3)) (simple : 8*h-3≠0) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ZMod p)=r*(4*r-3) → (n : ZMod q)=h*(4*h-3) →
      ∃ z k : ℕ, IsPractical z ∧ n=z+k*(4*k-3) := by
  have Q : q.Prime := Fact.out
  have P : p.Prime := Fact.out
  have qp := Q.pos
  have two := two_unit hp
  have qunit : (q:ZMod p)≠0 := fun e =>
    distinct (((Nat.prime_dvd_prime_iff_eq P Q).mp ((ZMod.natCast_eq_zero_iff ..).mp e)).symm)
  let m := p-1
  have mp : 0 < m := by dsimp [m]; omega
  obtain ⟨A,qle,start,dvd,lower,upper⟩ := centered_seed hp q (r-s) (sub_ne_zero.mpr different)
  let t₀ := 2^A
  let f (c d : ℕ) := 2^(m*c)*q^(m*d)
  have ok (c d : ℕ) : (f c d : ZMod p)=1 := by
    simp only [f,m,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul,
      ZMod.pow_card_sub_one_eq_one two,ZMod.pow_card_sub_one_eq_one qunit,one_pow,one_mul]
  have squared (c d : ℕ) : 2^(2*m*c)*q^(2*m*d)=(f c d)^2 := by
    dsimp [f]; rw [mul_pow,←pow_mul,←pow_mul]; congr 2 <;> ring
  obtain ⟨a,b,c,d,small,close⟩ := near_scales Q (by omega) (2*m) (by omega)
  rw [squared,squared] at small close
  let U := f c d
  let V := f a b
  have up : 0<U := by dsimp [U,f]; positivity
  have vp : 0<V := by dsimp [V,f]; positivity
  have vl : 1<V^2 := by
    change V^2<U^2 at small
    change 32*U^2≤33*V^2 at close
    have : 0<V^2 := by positivity
    omega
  have sp : 0<t₀ := by dsimp [t₀]; positivity
  obtain ⟨N,book⟩ := bracket (16*(p*t₀)^2) (U^2) (V^2) (by positivity) small vl close
  refine ⟨N,?_⟩
  intro n large same sameQ
  obtain ⟨i,j,lo,hi⟩ := book (9*n) (by omega)
  let t := t₀*U^i*V^j
  have shape : 2^(A+(m*c)*i+(m*a)*j)*q^((m*d)*i+(m*b)*j)=t := by
    dsimp [t,t₀,U,V,f]; simp only [pow_add,pow_mul,mul_pow]; ring
  have pers : (t:ZMod p)=(2^A:ZMod p) := by
    simp only [t,t₀,U,V,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ok,one_pow,mul_one]
  have monotone : t₀≤t := by
    dsimp only [t]
    exact (Nat.le_mul_of_pos_right t₀ (pow_pos up i)).trans (Nat.le_mul_of_pos_right _ (pow_pos vp j))
  have eqPower (x k : ℕ) : (x^2)^k=(x^k)^2 := by rw [←pow_mul,Nat.mul_comm 2 k,pow_mul]
  have identity : 16*(p*t₀)^2*((U^2)^i*(V^2)^j)=16*(p*t)^2 := by
    rw [eqPower,eqPower]; dsimp only [t]; ring
  rw [identity] at lo hi
  apply prime_window (by omega : q≠2) h r s (A+(m*c)*i+(m*a)*j) ((m*d)*i+(m*b)*j) n
    same.symm (roots.symm.trans same.symm) sameQ.symm simple
  · exact qle.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [shape]; exact start.trans monotone
  · rw [shape]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd _) _
  · rw [shape,pers]; exact pow_ne_zero _ two
  · rwa [shape,pers]
  · rwa [shape,pers]
  · rwa [shape]
  · rw [shape]; omega

end PracticalDecagonal

namespace PracticalDecagonal
open OMA.S_oeis_a373613

/-- At least two fifths of all residues modulo a prime p ≥ 5 have two
distinct decagonal roots, including a simple root. -/
theorem good_classes {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ good : Finset (ZMod p), 2*p ≤ 5*good.card ∧
      ∀ v ∈ good, ∃ r s : ZMod p, r≠s ∧ r*(4*r-3)=v ∧ s*(4*s-3)=v ∧ 8*r-3≠0 := by
  classical
  let I := Fin ((p-1)/2)
  let j (i : I) := i.val+1
  let root (z : ZMod p) := (3+z)/8
  let f (r : ZMod p) := r*(4*r-3)
  let value (i : I) := f (root (j i : ZMod p))
  have unit (x : ℕ) (pos : 0 < x) (small : x < p) : (x : ZMod p) ≠ 0 :=
    fun h => small.not_ge (Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff ..).mp h))
  have two : (2 : ZMod p) ≠ 0 := unit 2 (by decide) (by omega)
  have eight : (8 : ZMod p) ≠ 0 := by
    rw [show (8:ZMod p)=2^3 by ring]
    exact pow_ne_zero _ two
  have jpos (i : I) : 0 < j i := Nat.succ_pos _
  have jb (i : I) : 2*j i < p := by
    have := i.isLt; dsimp [j]; omega
  have jnz (i : I) : (j i : ZMod p) ≠ 0 := unit _ (jpos _) (by have := jb i; omega)
  have key (z : ZMod p) : 16*f (root z)=z^2-9 := by
    dsimp [f,root]; field_simp; ring
  have paired (z : ZMod p) : f (root z)=f (root (-z)) := by
    dsimp [f,root]; field_simp; ring
  have separatedRoots (i : I) : root (j i : ZMod p) ≠ root (-(j i : ZMod p)) := by
    intro e
    have addEq := (div_left_inj' eight).mp e
    have opp : (j i : ZMod p) = -(j i : ZMod p) := add_left_cancel addEq
    exact (mul_ne_zero two (jnz i)) (by linear_combination opp)
  have inj : Function.Injective value := by
    intro i k eq
    have e := congrArg (fun t : ZMod p => 16*t) eq
    change 16*f (root (j i : ZMod p))=16*f (root (j k : ZMod p)) at e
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
    have slope (z : ZMod p) : 8*root z-3=z := by dsimp [root]; field_simp; ring
    rw [slope]; exact jnz i

/-- A pair of distinct primes leaves at most 21/25 of its residue classes
available for sufficiently large exceptions. -/
theorem pair_sieve {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : 5 ≤ p) (hq : 5 ≤ q)
    (distinct : q ≠ p) :
    ∃ C : ℕ, ∃ bad : Finset (ZMod (p*q)), 25*bad.card ≤ 21*(p*q) ∧
      ∀ n : ℕ, C ≤ n → n ∈ S → (n:ZMod (p*q)) ∈ bad := by
  classical
  have P : p.Prime := Fact.out
  have Q : q.Prime := Fact.out
  obtain ⟨A,ac,acover⟩ := good_classes hp
  obtain ⟨B,bc,bcover⟩ := good_classes hq
  let e := ZMod.chineseRemainder ((Nat.coprime_primes P Q).mpr distinct.symm)
  let good := (A ×ˢ B).map e.symm.toEquiv.toEmbedding
  have cover (v : ZMod (p*q)) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n:ZMod (p*q))=v →
      v ∈ good → n ∉ S := by
    by_cases mem : v ∈ good
    · obtain ⟨⟨a,b⟩,belongs,eq⟩ := Finset.mem_map.mp mem
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp belongs
      obtain ⟨r,s,ne,e1,e2,_⟩ := acover a ha
      obtain ⟨t,_,_,e3,_,slope⟩ := bcover b hb
      obtain ⟨N,always⟩ := eventually_two_primes hp hq distinct r s t ne (e1.trans e2.symm) slope
      refine ⟨N,?_⟩
      intro n large rep _ failure
      have castE := congrArg e (rep.trans eq.symm)
      change e (n:ZMod (p*q))=e (e.symm (a,b)) at castE
      rw [map_natCast,e.apply_symm_apply] at castE
      exact failure.2 (always n large ((congrArg Prod.fst castE).trans e1.symm)
        ((congrArg Prod.snd castE).trans e3.symm))
    · exact ⟨0,fun _ _ _ h => (mem h).elim⟩
  choose threshold ht using cover
  refine ⟨Finset.univ.sup threshold,goodᶜ,?_,?_⟩
  · have H := Nat.mul_le_mul ac bc
    have frac : 4*(p*q) ≤ 25*(A.card*B.card) := by nlinarith only [H]
    rw [Finset.card_compl,ZMod.card,show good.card=A.card*B.card by simp [good]]
    omega
  · intro n large failure
    exact Finset.mem_compl.mpr fun inside =>
      ht (n:ZMod (p*q)) n ((Finset.le_sup (f:=threshold) (Finset.mem_univ _)).trans large) rfl inside failure

end PracticalDecagonal

namespace PracticalDecagonal
open OMA.S_oeis_a373613
open Classical

/-- A finite sieve of k pairs of primes confines every sufficiently large exception
to at most (21/25)^k of the residue classes of a single modulus. -/
theorem sieve_modulus (k : ℕ) : ∃ M C : ℕ, ∃ bad : Finset (ZMod M),
    0 < M ∧ 25^k*bad.card ≤ 21^k*M ∧
    ∀ n : ℕ, C ≤ n → n ∈ S → (n : ZMod M) ∈ bad := by
  classical
  induction k with
  | zero =>
    exact ⟨1,0,Finset.univ,by decide,by simp,fun _ _ _ => Finset.mem_univ _⟩
  | succ k ih =>
    obtain ⟨M,C,bad,Mpos,bound,covers⟩ := ih
    obtain ⟨p,big,prime⟩ := Nat.exists_infinite_primes (max (M+1) 5)
    have five : 5 ≤ p := (le_max_right ..).trans big
    have greater : M < p := lt_of_lt_of_le (Nat.lt_succ_self M) ((le_max_left ..).trans big)
    let : Fact p.Prime := ⟨prime⟩
    obtain ⟨q,bigger,Q⟩ := Nat.exists_infinite_primes (p+1)
    have distinct : q ≠ p := by omega
    have qfive : 5 ≤ q := by omega
    let : Fact q.Prime := ⟨Q⟩
    obtain ⟨D,other,count,coverOther⟩ := pair_sieve five qfive distinct
    have cp := (prime.coprime_iff_not_dvd.mpr (fun d => greater.not_ge (Nat.le_of_dvd Mpos d))).symm
    have cq := (Q.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd Mpos d; omega)).symm
    have cop := cp.mul_right cq
    let e := ZMod.chineseRemainder cop
    let both := (bad ×ˢ other).map e.symm.toEquiv.toEmbedding
    refine ⟨M*(p*q),max C D,both,Nat.mul_pos Mpos (Nat.mul_pos prime.pos Q.pos),?_,?_⟩
    · have H := Nat.mul_le_mul bound count
      simpa only [both,Finset.card_map,Finset.card_product,pow_succ,mul_assoc,mul_left_comm,mul_comm] using H
    · intro n large exc
      apply Finset.mem_map.mpr
      refine ⟨((n : ZMod M),(n : ZMod (p*q))),Finset.mem_product.mpr
        ⟨covers n ((le_max_left ..).trans large) exc,coverOther n ((le_max_right ..).trans large) exc⟩,?_⟩
      change e.symm ((n : ZMod M),(n : ZMod (p*q)))=(n : ZMod (M*(p*q)))
      apply e.injective
      rw [e.apply_symm_apply,map_natCast]
      rfl

/-- A bound for the exceptional count with an additive constant independent of x. -/
theorem sieve_count (k : ℕ) : ∃ B : ℕ, ∀ x : ℕ,
    25^k*(((Finset.range x).filter (fun n => n ∈ S)).card) ≤ 21^k*x+B := by
  classical
  obtain ⟨M,C,bad,Mpos,bound,covers⟩ := sieve_modulus k
  let : NeZero M := ⟨Mpos.ne'⟩
  refine ⟨25^k*(C+bad.card),?_⟩
  intro x
  let A := (Finset.range x).filter (fun n => n ∈ S)
  let early := A.filter (fun n => n < C)
  let late := A.filter (fun n => ¬ n < C)
  have total : (((Finset.range x).filter (fun n => n ∈ S)).card)=early.card+late.card := by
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
  have quotient : 25^k*bad.card*(x/M) ≤ 21^k*x := by
    calc
      _ ≤ 21^k*M*(x/M) := Nat.mul_le_mul_right _ bound
      _ = 21^k*(x/M*M) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  rw [total]
  calc
    _ ≤ 25^k*(C+bad.card*(x/M+1)) := Nat.mul_le_mul_left _ (Nat.add_le_add first last)
    _ = 25^k*bad.card*(x/M)+25^k*(C+bad.card) := by ring
    _ ≤ _ := Nat.add_le_add_right quotient _

/-- In the tail the proportion of exceptions is at most 1/d, for every
positive denominator d. This formulation uses only natural numbers. -/
theorem exception_fraction (d : ℕ) : ∃ N : ℕ, ∀ x : ℕ, N ≤ x → d*(((Finset.range x).filter (fun n => n ∈ S)).card) ≤ x := by
  have power (i : ℕ) : (i+1)*21^(4*i) ≤ 25^(4*i) := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [Nat.mul_succ, pow_add, pow_add]
      calc
        _ ≤ ((i+1)*21^(4*i))*25^4 := by
          have h : (i+1+1)*21^4 ≤ (i+1)*25^4 := by omega
          simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_right (21^(4*i)) h
        _ ≤ _ := Nat.mul_le_mul_right _ ih
  let k := 4*d
  have gap : d*21^k+1 ≤ 25^k := by
    have h := power d
    change (d+1)*21^k ≤ 25^k at h
    rw [Nat.add_mul,one_mul] at h
    have pos : 0 < 21^k := by positivity
    omega
  obtain ⟨B,h⟩ := sieve_count k
  refine ⟨d*B,?_⟩
  intro x large
  apply Nat.le_of_mul_le_mul_left (c:=25^k) _ (by positivity)
  calc
    25^k*(d*(((Finset.range x).filter (fun n => n ∈ S)).card)) = d*(25^k*(((Finset.range x).filter (fun n => n ∈ S)).card)) := by ring
    _ ≤ d*(21^k*x+B) := Nat.mul_le_mul_left d (h x)
    _ ≤ (d*21^k+1)*x := by rw [Nat.mul_add,Nat.add_mul,one_mul,mul_assoc]; omega
    _ ≤ _ := Nat.mul_le_mul_right x gap

/-- The exceptional set in A373613 has natural density zero. Here the
numerator counts exceptions in [0,x). -/
theorem exceptions_density_zero : Filter.Tendsto
    (fun x : ℕ => ((((Finset.range x).filter (fun n => n ∈ S)).card) : ℝ)/(x : ℝ)) Filter.atTop (nhds 0) := by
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
  have limBound : (d : ℝ)*(((Finset.range x).filter (fun n => n ∈ S)).card) ≤ x := by
    exact_mod_cast h x ((le_max_left ..).trans hx)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ xreal).mpr
  apply lt_of_mul_lt_mul_left (a:=(d : ℝ)) _ dreal.le
  calc
    (d : ℝ)*(((Finset.range x).filter (fun n => n ∈ S)).card) ≤ x := limBound
    _ < ((d : ℝ)*ε)*x := by simpa using mul_lt_mul_of_pos_right threshold xreal
    _ = _ := by ring

end PracticalDecagonal

namespace PracticalDecagonal
open OMA.S_oeis_a373613

/-- Three consecutive lifts suffice in the two split classes modulo 5 when
the step is chosen in the corresponding class modulo 5. -/
theorem five_lift (a b n : ℕ) (nmod : n%3=1)
    (cl : (n%5=0 ∧ ((2^a*3^b)%5=1 ∨ (2^a*3^b)%5=4)) ∨
          (n%5=2 ∧ ((2^a*3^b)%5=2 ∨ (2^a*3^b)%5=3))) :
    ∃ v < 3*(2^a*3^b), (v*(4*v-3)) ≡ n [MOD 5*(2^a*3^b)] := by
  let t := 2^a * 3^b
  have tp : 0<t := by dsimp [t]; positivity
  have qroot : (1:ZMod 3)*(4*1-3) = n := by
    have e : (n:ZMod 3)=(1:ℕ) := (ZMod.natCast_eq_natCast_iff ..).mpr (by exact nmod)
    rw [e]; decide
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u,ul,root⟩ := root_smooth (q:=3) (by decide) (1:ZMod 3) a b n qroot (by decide)
  have tab : ∀ A B R : ZMod 5, ((R=0 ∧ (B=1 ∨ B=4)) ∨ (R=2 ∧ (B=2 ∨ B=3))) →
      ∃ j : Fin 3, (A+j.val*B)*(4*(A+j.val*B)-3)=R := by decide
  have cond : (((n:ZMod 5)=0 ∧ ((t:ZMod 5)=1 ∨ (t:ZMod 5)=4)) ∨
      ((n:ZMod 5)=2 ∧ ((t:ZMod 5)=2 ∨ (t:ZMod 5)=3))) := by
    have tr (v c : ℕ) (hc : c<5) (eq : v%5=c) : (v:ZMod 5) = c :=
      (ZMod.natCast_eq_natCast_iff ..).mpr (Eq.trans eq (Nat.mod_eq_of_lt hc).symm)
    rcases cl with ⟨hr,ht|ht⟩|⟨hr,ht|ht⟩
    · exact Or.inl ⟨tr n 0 (by decide) hr, Or.inl (tr t 1 (by decide) ht)⟩
    · exact Or.inl ⟨tr n 0 (by decide) hr, Or.inr (tr t 4 (by decide) ht)⟩
    · exact Or.inr ⟨tr n 2 (by decide) hr, Or.inl (tr t 2 (by decide) ht)⟩
    · exact Or.inr ⟨tr n 2 (by decide) hr, Or.inr (tr t 3 (by decide) ht)⟩
  obtain ⟨j,done⟩ := tab u t n cond
  have jt : j.val*t ≤ 2*t := Nat.mul_le_mul_right t (by omega)
  refine ⟨u+j.val*t,by change u+j.val*t < 3*t; change u<t at ul; omega,?_⟩
  have cop : Nat.Coprime 5 t := (show Nat.Coprime 5 2 by decide).pow_right a |>.mul_right
    ((show Nat.Coprime 5 3 by decide).pow_right b)
  apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
  constructor
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [cast_index]; simpa only [Nat.cast_add,Nat.cast_mul] using done
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    have old := (ZMod.natCast_eq_natCast_iff ..).mpr root
    change ((u*(4*u-3) : ℕ) : ZMod t) = n at old
    rw [cast_index] at old ⊢
    simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero] using old


theorem five_sigma (a b : ℕ) : (∑ d ∈ (5*(2^a*3^b)).divisors, d) =
    6*(∑ i ∈ Finset.range (a+1), 2^i)*(∑ i ∈ Finset.range (b+1), 3^i) := by
  have A : Nat.Coprime 5 (2^a*3^b) :=
    ((show Nat.Coprime 5 2 by decide).pow_right a).mul_right ((show Nat.Coprime 5 3 by decide).pow_right b)
  have B : Nat.Coprime (2^a) (3^b) := Nat.Coprime.pow a b (by decide)
  rw [Nat.Coprime.sum_divisors_mul A,Nat.Coprime.sum_divisors_mul B,
    Nat.sum_divisors_prime_pow Nat.prime_two,Nat.sum_divisors_prime_pow Nat.prime_three,
    show (∑ d ∈ Nat.divisors 5,d)=6 by decide]
  ring

/-- A short interval for a decagonal index ensures the practical cofactor is positive and small. -/
theorem five_window (a b n : ℕ) (nmod : n%3=1) (ha : 3 ≤ 2^a) (base : 5 ≤ 2^a*3^b)
    (cl : (n%5=0 ∧ ((2^a*3^b)%5=1 ∨ (2^a*3^b)%5=4)) ∨
          (n%5=2 ∧ ((2^a*3^b)%5=2 ∨ (2^a*3^b)%5=3)))
    (lo : 36*(2^a*3^b)^2 ≤ n)
    (hi : n ≤ (5*(2^a*3^b))*(∑ d ∈ (5*(2^a*3^b)).divisors, d)) :
    n ∉ S := by
  let t := 2^a*3^b
  have ht : 0<t := by dsimp [t]; positivity
  obtain ⟨v,hv,hr⟩ := five_lift a b n nmod cl
  change v < 3*t at hv
  change 36*t^2 ≤ n at lo
  change n ≤ (5*t)*(∑ d ∈ (5*t).divisors, d) at hi
  have sq := Nat.pow_lt_pow_left hv (by decide : 2≠0)
  have pt : (v*(4*v-3)) < n := by
    have le : v*(4*v-3) ≤ v*(4*v) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    nlinarith only [le,lo,sq]
  have div : 5*t ∣ n-(v*(4*v-3)) := (Nat.modEq_iff_dvd' pt.le).mp hr
  obtain ⟨q,hq⟩ := div
  have E : 5*t*q + (v*(4*v-3)) = n := by omega
  have D := practical_smooth 3 a b (by decide) ha
  have sig : t ≤ ∑ d ∈ t.divisors,d := Finset.single_le_sum (f:=fun i : ℕ => i)
    (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ ht.ne')
  have D5 : IsPractical (5*t) := by
    rw [Nat.mul_comm]; exact practical_mul D (by decide) (by change 5≤t at base; omega)
  have qpos : 0<q := by
    cases q with
    | zero =>
      have bad : (v*(4*v-3))=n := by simpa using E
      exact (pt.ne bad).elim
    | succ q => exact Nat.succ_pos _
  have qle : q ≤ (∑ d ∈ (5*t).divisors,d) := Nat.le_of_mul_le_mul_left
    (le_trans (by omega : 5*t*q≤n) hi) (by positivity)
  exact fun failure => failure.2 ⟨5*t*q,v,practical_mul D5 qpos (by omega),E.symm⟩





private theorem four_mod (h : ℕ) : 4^h%5=1 ∨ 4^h%5=4 := by
  induction h with
  | zero => decide
  | succ h ih => rw [pow_succ,Nat.mul_mod]; rcases ih with e|e <;> rw [e] <;> decide

/-- Multiplication by powers of four preserves both the required pair spacing
and the lower bound on the divisor sum of each seed. -/
theorem scaled_window (a b s W h n : ℕ) (nmod : n%3=1) (ha : 3≤2^a) (base : 5 ≤ s) (shape : 2^a*3^b=s)
    (weight : (∑ d ∈ (5*s).divisors, d)=W)
    (cl : (n%5=0 ∧ (s%5=1 ∨ s%5=4)) ∨ (n%5=2 ∧ (s%5=2 ∨ s%5=3)))
    (low : 36*s^2*16^h≤n) (high : n≤5*s*W*16^h) : n ∉ S := by
  let z := 4^h
  have zpos : 0<z := by dsimp [z]; positivity
  have zmod := four_mod h
  change z%5=1 ∨ z%5=4 at zmod
  have zs : z^2=16^h := by dsimp [z]; rw [← pow_mul,Nat.mul_comm h 2,pow_mul]; rfl
  have t : 2^(a+2*h)*3^b=z*s := by
    rw [pow_add,pow_mul,←shape]; dsimp [z]; ring
  apply five_window (a+2*h) b n nmod (ha.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  · rw [t]; exact base.trans (Nat.le_mul_of_pos_left _ zpos)
  · rw [t, Nat.mul_mod z s]
    rcases cl with ⟨N,S|S⟩|⟨N,S|S⟩ <;> rcases zmod with Z|Z <;> simp [N,S,Z]
  · rw [t]
    rw [←zs] at low
    convert low using 1; ring
  · rw [t]
    have H := sigma_mul_lower z (5*s) zpos (by omega)
    rw [weight,show z*(5*s)=5*(z*s) by ring] at H
    calc
      n ≤ 5*s*W*16^h := high
      _ = (5*(z*s))*(z*W) := by rw [←zs]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ H

private theorem annulus (A n : ℕ) (apos : 0<A) (large : A≤n) :
    ∃ h : ℕ, A*16^h≤n ∧ n < (16*A)*16^h := by
  let h := Nat.log 16 (n/A)
  have q : 0<n/A := Nat.div_pos large apos
  have L := Nat.pow_log_le_self 16 q.ne'
  have U := Nat.lt_pow_succ_log_self (by decide : 1<16) (n/A)
  refine ⟨h,?_,?_⟩
  · simpa [h,Nat.mul_comm] using (Nat.le_div_iff_mul_le apos).mp L
  · have B := (Nat.div_lt_iff_lt_mul apos).mp U
    change n < 16^(h+1)*A at B
    rw [pow_succ] at B
    convert B using 1; ring

theorem cover_0 (n : ℕ) (large : 13613214 ≤ n) (nmod : n%3=1) (r : n%5=0) : n ∉ S := by
  obtain ⟨h,lower,upper⟩ := annulus 13613214 n (by decide) large
  by_cases h0 : n≤28529280*16^h
  · apply scaled_window 6 2 576 9906 h n nmod (by decide) (by decide) (by decide)
    · rw [show 576=2^6*3^2 by decide,five_sigma]; decide
    · exact Or.inl ⟨r,by decide⟩
    · change 11943936*16^h ≤ n; omega
    · change n ≤ 28529280*16^h; omega
  by_cases h1 : n≤65318400*16^h
  · apply scaled_window 5 3 864 15120 h n nmod (by decide) (by decide) (by decide)
    · rw [show 864=2^5*3^3 by decide,five_sigma]; decide
    · exact Or.inl ⟨r,by decide⟩
    · change 26873856*16^h ≤ n; omega
    · change n ≤ 65318400*16^h; omega
  by_cases h2 : n≤145838880*16^h
  · apply scaled_window 4 4 1296 22506 h n nmod (by decide) (by decide) (by decide)
    · rw [show 1296=2^4*3^4 by decide,five_sigma]; decide
    · exact Or.inl ⟨r,by decide⟩
    · change 60466176*16^h ≤ n; omega
    · change n ≤ 145838880*16^h; omega
  apply scaled_window 3 5 1944 32760 h n nmod (by decide) (by decide) (by decide)
  · rw [show 1944=2^3*3^5 by decide,five_sigma]; decide
  · exact Or.inl ⟨r,by decide⟩
  · change 136048896*16^h ≤ n; omega
  · change n ≤ 318427200*16^h; omega

theorem cover_2 (n : ℕ) (large : 13613214 ≤ n) (nmod : n%3=1) (r : n%5=2) : n ∉ S := by
  obtain ⟨h,lower,upper⟩ := annulus 13613214 n (by decide) large
  by_cases h0 : n≤16070400*16^h
  · apply scaled_window 4 3 432 7440 h n nmod (by decide) (by decide) (by decide)
    · rw [show 432=2^4*3^3 by decide,five_sigma]; decide
    · exact Or.inr ⟨r,by decide⟩
    · change 6718464*16^h ≤ n; omega
    · change n ≤ 16070400*16^h; omega
  by_cases h1 : n≤35283600*16^h
  · apply scaled_window 3 4 648 10890 h n nmod (by decide) (by decide) (by decide)
    · rw [show 648=2^3*3^4 by decide,five_sigma]; decide
    · exact Or.inr ⟨r,by decide⟩
    · change 15116544*16^h ≤ n; omega
    · change n ≤ 35283600*16^h; omega
  by_cases h2 : n≤74299680*16^h
  · apply scaled_window 2 5 972 15288 h n nmod (by decide) (by decide) (by decide)
    · rw [show 972=2^2*3^5 by decide,five_sigma]; decide
    · exact Or.inr ⟨r,by decide⟩
    · change 34012224*16^h ≤ n; omega
    · change n ≤ 74299680*16^h; omega
  by_cases h3 : n≤114566400*16^h
  · apply scaled_window 7 2 1152 19890 h n nmod (by decide) (by decide) (by decide)
    · rw [show 1152=2^7*3^2 by decide,five_sigma]; decide
    · exact Or.inr ⟨r,by decide⟩
    · change 47775744*16^h ≤ n; omega
    · change n ≤ 114566400*16^h; omega
  apply scaled_window 6 3 1728 30480 h n nmod (by decide) (by decide) (by decide)
  · rw [show 1728=2^6*3^3 by decide,five_sigma]; decide
  · exact Or.inr ⟨r,by decide⟩
  · change 107495424*16^h ≤ n; omega
  · change n ≤ 263347200*16^h; omega



end PracticalDecagonal

namespace OMA.R_oeis_a373613_R2
open OMA.S_oeis_a373613

/-- The endpoint certificate also appears as a separate step in PR #117271. -/
def H1 : Prop := 13613213 ∈ S

/-- Only thirteen classes modulo 15 remain above the proposed endpoint. -/
def H2 : Prop := ∀ n ∈ S, n % 15 ≠ 7 → n % 15 ≠ 10 → n ≤ 13613213

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373613.main := by
  intro endpoint remaining
  have bound (n : ℕ) (exc : n ∈ S) : n ≤ 13613213 := by
    by_contra! large
    by_cases seven : n%15=7
    · exact PracticalDecagonal.cover_2 n (by omega) (by omega) (by omega) exc
    by_cases ten : n%15=10
    · exact PracticalDecagonal.cover_0 n (by omega) (by omega) (by omega) exc
    exact large.not_ge (remaining n exc seven ten)
  have finite : S.Finite := (Set.finite_le_nat 13613213).subset fun n hn => bound n hn
  exact ⟨finite,endpoint,bound⟩

end OMA.R_oeis_a373613_R2

