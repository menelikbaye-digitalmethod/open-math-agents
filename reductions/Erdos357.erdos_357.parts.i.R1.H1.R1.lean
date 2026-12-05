import OMAReductions.R_Erdos357_erdos_357_parts_i_R1

/-!
# Erdős 357, dyadic unit jumps and ends of consecutive runs

The accepted reduction in PR #29602 separates the unit jumps from the other fixed jump sizes.
The desk's earlier note 546776 points out that one long run cannot account for numerous
separated pairs. Here the total contribution of long-run interiors is small uniformly over
all finite sequences with distinct contiguous interval sums. An odd-length block centered at
x has sum p*x for each allowed odd length p. Among centers divisible by one of a finite set
of large primes, the quotients by their chosen primes are distinct. The remaining centers
occupy a small proportion of residue classes. A unit jump close to a run end can be counted
using that end and its bounded offset, with a bounded loss at the upper dyadic boundary.

The two remaining hypotheses ask for vanishing density of ends of two-term runs and of ends
of longer runs. The original conjecture about all contiguous sums remains open.

Related work includes Hegyvári, On consecutive sums in sequences (1986), the bounded-gap
results of Hegyvári, Pach and Tang (arXiv:2611.30462), and Snively's finite obstructions
to pairs of consecutive runs (QL-0023, Lemma 4.7). The argument uses the divergence of the
sum of prime reciprocals from Mathlib. GPT-6.2 Sol formalized the finite sieve and run-end
count. GPT-6.2 Astra developed the centered-interval argument and combined the proofs.
-/

namespace Erdos357DyadicRunEndsR1Support

namespace E357

open Finset

/-- Arbitrarily large finite sums of reciprocals of primes above any cutoff.
The elementary half-mass lemma is the ingredient in Mathlib's proof that
the series of prime reciprocals diverges. -/
theorem prime_reciprocal_mass (K n : ℕ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ K ≤ p) ∧
      (n : ℝ)/2 ≤ ∑ p ∈ P, (1 : ℝ)/(p : ℝ) := by
  induction n with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨P,hP,hS⟩ := ih
    let L := K + P.sup id + 1
    let Q := (4 ^ (L.primesBelow.card + 1)).succ.primesBelow \ L.primesBelow
    have low (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ L ≤ p := by
      obtain ⟨hp1,hp2⟩ := mem_sdiff.mp hp
      have pr := Nat.prime_of_mem_primesBelow hp1
      exact ⟨pr,le_of_not_gt (fun h => hp2 (Nat.mem_primesBelow.mpr ⟨h,pr⟩))⟩
    have apart : Disjoint P Q := by
      apply Finset.disjoint_left.mpr
      intro p hp hq
      have h : p ≤ P.sup id := Finset.le_sup (f:=id) hp
      have := (low p hq).2
      dsimp [L] at this
      omega
    have mass : (1/2 : ℝ) ≤ ∑ p ∈ Q, (1 : ℝ)/(p : ℝ) :=
      one_half_le_sum_primes_ge_one_div L
    refine ⟨P ∪ Q,?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with h | h
      · exact hP p h
      · exact ⟨(low p h).1,by have := (low p h).2; dsimp [L] at this; omega⟩
    · rw [sum_union apart, Nat.cast_succ]
      linarith

theorem reciprocal_le_one {p : ℕ} (hp : 1 ≤ p) :
    (1 : ℝ)/(p : ℝ) ≤ 1 := by
  have h : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  apply (div_le_iff₀ (by linarith : 0 < (p : ℝ))).mpr
  simpa using h

/-- A finite elementary product inequality, avoiding any use of logarithms. -/
theorem product_sum_bound (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) :
    (1 + ∑ p ∈ P, (1 : ℝ)/(p : ℝ)) *
      (∏ p ∈ P, (1 - (1 : ℝ)/(p : ℝ))) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have p1 := hP p (mem_insert_self _ _)
    have posP (q : ℕ) (hq : q ∈ P) : 1 ≤ q := hP q (mem_insert_of_mem hq)
    let a : ℝ := 1/(p : ℝ)
    let s : ℝ := ∑ q ∈ P, (1 : ℝ)/(q : ℝ)
    let v : ℝ := ∏ q ∈ P, (1 - (1 : ℝ)/(q : ℝ))
    have a0 : 0 ≤ a := by dsimp [a]; positivity
    have a1 : a ≤ 1 := reciprocal_le_one p1
    have s0 : 0 ≤ s := by dsimp [s]; positivity
    have v0 : 0 ≤ v := Finset.prod_nonneg fun q hq => sub_nonneg.mpr (reciprocal_le_one (posP q hq))
    have hsmall : (1 + (a+s)) * (1-a) ≤ 1+s := by
      nlinarith [mul_nonneg a0 a0,mul_nonneg a0 s0]
    rw [sum_insert hp, prod_insert hp]
    change (1+(a+s))*((1-a)*v) ≤ 1
    calc
      _ = ((1+(a+s))*(1-a))*v := by ring
      _ ≤ (1+s)*v := mul_le_mul_of_nonneg_right hsmall v0
      _ ≤ 1 := ih posP

/-- A finite set of arbitrarily large primes whose coprime residue density is small. -/
theorem small_prime_product (K : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ K ≤ p) ∧
      (∏ p ∈ P, (1 - (1 : ℝ)/(p : ℝ))) ≤ η := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2/η)
  obtain ⟨P,hP,hS⟩ := prime_reciprocal_mass K n
  refine ⟨P,hP,?_⟩
  let s : ℝ := ∑ p ∈ P, (1 : ℝ)/(p : ℝ)
  let v : ℝ := ∏ p ∈ P, (1 - (1 : ℝ)/(p : ℝ))
  have hmass : (n : ℝ)/2 ≤ s := hS
  have s0 : 0 ≤ s := by dsimp [s]; positivity
  have bound : (1+s)*v ≤ 1 := product_sum_bound P (fun p hp => (hP p hp).1.one_le)
  have big : 1 < (1+s)*η := by
    have h := (div_lt_iff₀ hη).mp hn
    have mono := mul_le_mul_of_nonneg_right hmass hη.le
    nlinarith
  change v ≤ η
  by_contra h
  have lt := mul_lt_mul_of_pos_left (lt_of_not_ge h) (show 0 < 1+s by linarith)
  linarith

/-- The Euler product for the product of a set of distinct primes. -/
theorem prime_product_totient (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    let Q := ∏ p ∈ P, p
    (Q.totient : ℝ) = (Q : ℝ) * (∏ p ∈ P, (1 - (1 : ℝ)/(p : ℝ))) := by
  let Q := ∏ p ∈ P, p
  have Qpos : 0 < Q := Finset.prod_pos (fun p hp => (hP p hp).pos)
  have fac : Q.primeFactors = P := Nat.primeFactors_prod hP
  have eqn := Nat.totient_mul_prod_primeFactors Q
  rw [fac] at eqn
  change Q.totient * Q = Q * (∏ p ∈ P, (p-1)) at eqn
  rw [Nat.mul_comm Q] at eqn
  have hNat : Q.totient = ∏ p ∈ P, (p-1) := Nat.eq_of_mul_eq_mul_right Qpos eqn
  change (Q.totient : ℝ) = (Q : ℝ) * _
  rw [hNat, Nat.cast_prod]
  change (∏ p ∈ P, ((p-1 : ℕ) : ℝ)) = ((∏ p ∈ P, p : ℕ) : ℝ) * _
  rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (hP p hp).one_le, Nat.cast_one]
  have ne : (p : ℝ) ≠ 0 := by exact_mod_cast (hP p hp).ne_zero
  field_simp

/-- Quotient and remainder bound on numbers avoiding a finite product of primes. -/
theorem avoiding_card (P B : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (T : ℕ)
    (hB : ∀ x ∈ B, x ≤ T) (avoid : ∀ x ∈ B, ∀ p ∈ P, ¬p ∣ x) :
    (B.card : ℝ) ≤ (T : ℝ) * (∏ p ∈ P, (1 - (1 : ℝ)/(p : ℝ))) +
      ((∏ p ∈ P, p : ℕ) : ℝ) := by
  classical
  let Q := ∏ p ∈ P, p
  let R := (range Q).filter (fun r => Q.Coprime r)
  have Qpos : 0 < Q := Finset.prod_pos (fun p hp => (hP p hp).pos)
  have fac : Q.primeFactors = P := Nat.primeFactors_prod hP
  have cop (x : ℕ) (hx : x ∈ B) : Q.Coprime x := by
    by_contra h
    obtain ⟨p,hp,pQ,px⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have pm : p ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,pQ,Qpos.ne'⟩
    rw [fac] at pm
    exact avoid x hx p pm px
  have count : B.card ≤ ((range (T/Q+1)) ×ˢ R).card := by
    apply Finset.card_le_card_of_injOn (fun x => (x/Q,x%Q))
    · intro x hx
      have b : x/Q ≤ T/Q := Nat.div_le_div_right (hB x hx)
      have hmod : Q.Coprime (x%Q) := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec]
        exact cop x hx
      change (x/Q,x%Q) ∈ (range (T/Q+1)) ×ˢ R
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le b),mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ Qpos),hmod⟩⟩
    · intro x hx y hy eq
      have e1 : x/Q = y/Q := congrArg Prod.fst eq
      have e2 : x%Q = y%Q := congrArg Prod.snd eq
      calc
        x = x%Q + Q*(x/Q) := (Nat.mod_add_div x Q).symm
        _ = y%Q + Q*(y/Q) := by rw [e1,e2]
        _ = y := Nat.mod_add_div y Q
  have rcard : R.card = Q.totient := (Nat.totient_eq_card_coprime Q).symm
  rw [card_product,card_range,rcard] at count
  have realCount : (B.card : ℝ) ≤ (((T/Q+1 : ℕ) : ℝ)) * (Q.totient : ℝ) := by exact_mod_cast count
  rw [Nat.cast_add,Nat.cast_one,add_mul] at realCount
  let v : ℝ := ∏ p ∈ P, (1 - (1 : ℝ)/(p : ℝ))
  have φ : (Q.totient : ℝ) = (Q : ℝ)*v := prime_product_totient P hP
  have v0 : 0 ≤ v := Finset.prod_nonneg fun p hp => sub_nonneg.mpr (reciprocal_le_one (hP p hp).one_le)
  have hq : ((T/Q : ℕ) : ℝ) * (Q : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.div_mul_le_self T Q
  have htot : (Q.totient : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.totient_le Q
  change (B.card : ℝ) ≤ (T : ℝ)*v + Q
  apply realCount.trans
  calc
    _ = (((T/Q : ℕ) : ℝ) * (Q : ℝ))*v + (Q.totient : ℝ) := by
      rw [φ]; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hq v0) htot

/-- All multiples of selected primes inject into a short interval of quotients. -/
theorem dividing_card (P B : Finset ℕ) (K M T : ℕ) (hK : 0 < K)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ K ≤ p ∧ p ≤ M) (hB : ∀ x ∈ B, x ≤ T)
    (exists_divisor : ∀ x ∈ B, ∃ p ∈ P, p ∣ x)
    (unique : ∀ x ∈ B, ∀ y ∈ B, ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ M →
      ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ M → p*x=q*y → x=y) :
    B.card ≤ T/K+1 := by
  classical
  let p (x : ℕ) := if hx : x ∈ B then Classical.choose (exists_divisor x hx) else 1
  have chosen (x : ℕ) (hx : x ∈ B) : p x ∈ P ∧ p x ∣ x := by
    simpa only [p, dif_pos hx] using Classical.choose_spec (exists_divisor x hx)
  have mul (x : ℕ) (hx : x ∈ B) : p x*(x/p x)=x := Nat.mul_div_cancel' (chosen x hx).2
  have count : B.card ≤ (range (T/K+1)).card := by
    apply Finset.card_le_card_of_injOn (fun x => x/p x)
    · intro x hx
      have hk := (hP (p x) (chosen x hx).1).2.2.1
      have bound : (x/p x)*K ≤ T := by
        calc
          _ ≤ (x/p x)*(p x) := Nat.mul_le_mul_left _ hk
          _ = x := by rw [Nat.mul_comm, mul x hx]
          _ ≤ T := hB x hx
      change x/p x ∈ range (T/K+1)
      exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hK).mpr bound))
    · intro x hx y hy eq
      change x/p x = y/p y at eq
      have xspec := hP (p x) (chosen x hx).1
      have yspec := hP (p y) (chosen y hy).1
      have cross : p y*x = p x*y := by
        calc
          _ = p y*(p x*(x/p x)) := congrArg (fun t => p y*t) (mul x hx).symm
          _ = p x*(p y*(y/p y)) := by rw [eq]; ac_rfl
          _ = p x*y := congrArg (fun t => p x*t) (mul y hy)
      exact unique x hx y hy _ yspec.1 yspec.2.1 yspec.2.2.2 _ xspec.1 xspec.2.1 xspec.2.2.2 cross
  simpa only [card_range] using count

/-- Finite-prime sieve: centered lengths up to `M` force a uniformly sparse set. -/
theorem sparse_centers (ε : ℝ) (hε : 0 < ε) :
    ∃ M C : ℕ, 1 ≤ M ∧ ∀ c : ℕ, C ≤ c → ∀ B : Finset ℕ,
      (∀ x ∈ B, 1 ≤ x ∧ x ≤ 3*c) →
      (∀ x ∈ B, ∀ y ∈ B, ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ M →
        ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ M → p*x=q*y → x=y) →
      (B.card : ℝ) ≤ ε*c := by
  classical
  obtain ⟨k,hk⟩ := exists_nat_gt (12/ε)
  let K := k+3
  have K3 : 3 ≤ K := by dsimp [K]; omega
  have Kpos : 0 < K := by omega
  have Kr : 0 < (K : ℝ) := by exact_mod_cast Kpos
  have coef : (3 : ℝ)/(K : ℝ) ≤ ε/4 := by
    have growth := (div_lt_iff₀ hε).mp hk
    have kK : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show k ≤ K by dsimp [K]; omega)
    have mono := mul_le_mul_of_nonneg_right kK hε.le
    apply (div_le_iff₀ Kr).mpr
    nlinarith
  obtain ⟨P,hP,hsmall⟩ := small_prime_product K (ε/12) (by positivity)
  let M := P.sup id + 1
  let Q := ∏ p ∈ P, p
  let v : ℝ := ∏ p ∈ P, (1 - (1 : ℝ)/(p : ℝ))
  obtain ⟨C,hC⟩ := exists_nat_gt (2*((Q : ℝ)+1)/ε)
  refine ⟨M,C,by dsimp [M]; omega,?_⟩
  intro c hc B hB unique
  let D := B.filter (fun x => ∃ p ∈ P, p ∣ x)
  let A := B.filter (fun x => ¬ ∃ p ∈ P, p ∣ x)
  have dom (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 3 ≤ p ∧ K ≤ p ∧ p ≤ M := by
    have up : p ≤ P.sup id := Finset.le_sup (f:=id) hp
    exact ⟨(hP p hp).1,K3.trans (hP p hp).2,(hP p hp).2,by dsimp [M]; omega⟩
  have dSub : D ⊆ B := filter_subset _ _
  have aSub : A ⊆ B := filter_subset _ _
  have dCount := dividing_card P D K M (3*c) Kpos dom (fun x hx => (hB x (dSub hx)).2)
    (fun x hx => (mem_filter.mp hx).2)
    (fun x hx y hy p hp p3 pm q hq q3 qm eq => unique x (dSub hx) y (dSub hy) p hp p3 pm q hq q3 qm eq)
  have aCount := avoiding_card P A (fun p hp => (hP p hp).1) (3*c)
    (fun x hx => (hB x (aSub hx)).2) (fun x hx p hp h => (mem_filter.mp hx).2 ⟨p,hp,h⟩)
  change (A.card : ℝ) ≤ ((3*c : ℕ) : ℝ)*v + Q at aCount
  have dReal : (D.card : ℝ) ≤ ((3*c/K : ℕ) : ℝ) + 1 := by exact_mod_cast dCount
  have quotBound : ((3*c/K : ℕ) : ℝ) ≤ (3 : ℝ)*(c : ℝ)/(K : ℝ) := by
    have h := Nat.cast_div_le (α:=ℝ) (m:=3*c) (n:=K)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  have dFinal : (D.card : ℝ) ≤ (ε/4)*(c : ℝ)+1 := by
    calc
      _ ≤ _ := dReal
      _ ≤ (3 : ℝ)*(c : ℝ)/(K : ℝ)+1 := add_le_add quotBound le_rfl
      _ = ((3 : ℝ)/(K : ℝ))*(c : ℝ)+1 := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right coef (show 0 ≤ (c:ℝ) by positivity)) le_rfl
  have aFinal : (A.card : ℝ) ≤ (ε/4)*(c : ℝ)+Q := by
    calc
      _ ≤ ((3*c : ℕ) : ℝ)*v+Q := aCount
      _ ≤ ((3*c : ℕ) : ℝ)*(ε/12)+Q := add_le_add
        (mul_le_mul_of_nonneg_left (show v ≤ ε/12 from hsmall) (show 0 ≤ ((3*c : ℕ) : ℝ) by positivity)) le_rfl
      _ = _ := by push_cast; ring
  have split : D.card+A.card=B.card := card_filter_add_card_filter_not (s:=B) (fun x => ∃ p ∈ P, p ∣ x)
  have splitR : (D.card : ℝ)+(A.card : ℝ)=(B.card : ℝ) := by exact_mod_cast split
  have large := (div_lt_iff₀ hε).mp hC
  have cC : (C : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have mono := mul_le_mul_of_nonneg_right cC hε.le
  nlinarith [dFinal,aFinal,splitR]

end E357

namespace E357

open Finset

/-- A run of unit jumps gives the exact value at every offset reached. -/
lemma unit_chain_value {k : ℕ} (a : Fin k → ℤ) (i : Fin k) (s : ℕ)
    (h : ∀ t < s, (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1) a (i.val+t)) (hb : i.val+s<k) :
    a ⟨i.val+s,hb⟩ = a i + (s : ℤ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    obtain ⟨hn,he⟩ := h s (Nat.lt_succ_self s)
    have hprev : i.val+s<k := by omega
    have hv := ih (fun t ht => h t (by omega)) hprev
    have eq : (⟨i.val+(s+1),hb⟩ : Fin k) = ⟨i.val+s+1,hn⟩ := Fin.ext (by change i.val+(s+1)=i.val+s+1; omega)
    rw [eq,he,hv]
    omega

/-- For a non-long unit start, select the last unit start before its first
    failed unit jump, retaining the exact offset and value. -/
lemma short_start_data {k : ℕ} (a : Fin k → ℤ) (c m : ℕ) (i : Fin k)
    (hi : i∈(fun {k : ℕ} (a : Fin k → ℤ) (c : ℕ) => (show Finset (Fin k) from by classical exact Finset.univ.filter (fun i => (c : ℤ) ≤ a i ∧ a i < 2*(c : ℤ) ∧ (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1) a i.val))) a c) (hshort : i∉(fun {k : ℕ} (a : Fin k → ℤ) (c m : ℕ) => (show Finset (Fin k) from by classical exact ((fun {k : ℕ} (a : Fin k → ℤ) (c : ℕ) => (show Finset (Fin k) from by classical exact Finset.univ.filter (fun i => (c : ℤ) ≤ a i ∧ a i < 2*(c : ℤ) ∧ (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1) a i.val))) a c).filter (fun i => ∀ t < m, (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1) a (i.val+t)))) a c m) :
    ∃ (s : ℕ) (j : Fin k), s < m ∧ j.val=i.val+s ∧ (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1) a j.val ∧
      ¬(fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1) a (j.val+1) ∧ a j=a i+(s : ℤ) := by
  let unitAt := (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1)
  let starts := (fun {k : ℕ} (a : Fin k → ℤ) (c : ℕ) => (show Finset (Fin k) from by classical exact Finset.univ.filter (fun i => (c : ℤ) ≤ a i ∧ a i < 2*(c : ℤ) ∧ unitAt a i.val)))
  let longStarts := (fun {k : ℕ} (a : Fin k → ℤ) (c m : ℕ) => (show Finset (Fin k) from by classical exact (starts a c).filter (fun i => ∀ t < m, unitAt a (i.val+t))))
  change (i∈starts a c) at hi
  change (i∉longStarts a c m) at hshort
  change (∃ (s : ℕ) (j : Fin k), s < m ∧ j.val=i.val+s ∧ unitAt a j.val ∧
      ¬unitAt a (j.val+1) ∧ a j=a i+(s : ℤ))
  classical
  have his : (c : ℤ)≤a i ∧ a i<2*(c : ℤ) ∧ unitAt a i.val := by
    simpa only [starts,Finset.mem_filter,Finset.mem_univ,true_and] using hi
  have hfail : ¬ ∀ t < m, unitAt a (i.val+t) := by
    intro h
    apply hshort
    unfold longStarts
    exact Finset.mem_filter.mpr ⟨hi,h⟩
  have hex : ∃ t : ℕ, t < m ∧ ¬unitAt a (i.val+t) := by
    push Not at hfail
    exact hfail
  let t := Nat.find hex
  have ht : t < m ∧ ¬unitAt a (i.val+t) := Nat.find_spec hex
  have hpos : 0<t := by
    by_contra h
    have e : t=0 := by omega
    exact ht.2 (by simpa [e] using his.2.2)
  have prev (s : ℕ) (hs : s<t) : unitAt a (i.val+s) := by
    by_contra hn
    exact Nat.find_min hex hs ⟨by omega,hn⟩
  let s := t-1
  have hs : s<t := by dsimp [s]; omega
  have hbound : i.val+s<k := by
    obtain ⟨h,_⟩ := prev s hs
    omega
  let j : Fin k := ⟨i.val+s,hbound⟩
  have hjbad : ¬unitAt a (j.val+1) := by
    have eq : j.val+1=i.val+t := by dsimp [j,s]; omega
    rw [eq]
    exact ht.2
  refine ⟨s,j,by omega,rfl,prev s hs,hjbad,?_⟩
  exact unit_chain_value a i s (fun u hu => prev u (by omega)) hbound

/-- Short unit starts are either within m offsets of a run end in the same
    dyadic interval or within m integer values of its upper endpoint. -/
theorem count_by_ends {k : ℕ} (a : Fin k → ℤ) (ha : StrictMono a) (c m : ℕ)
    (hm : 1 ≤ m) :
    ((fun {k : ℕ} (a : Fin k → ℤ) (c : ℕ) => (show Finset (Fin k) from by classical exact Finset.univ.filter (fun i => (c : ℤ) ≤ a i ∧ a i < 2*(c : ℤ) ∧ (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1) a i.val))) a c).card ≤ ((fun {k : ℕ} (a : Fin k → ℤ) (c m : ℕ) => (show Finset (Fin k) from by classical exact ((fun {k : ℕ} (a : Fin k → ℤ) (c : ℕ) => (show Finset (Fin k) from by classical exact Finset.univ.filter (fun i => (c : ℤ) ≤ a i ∧ a i < 2*(c : ℤ) ∧ (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1) a i.val))) a c).filter (fun i => ∀ t < m, (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1) a (i.val+t)))) a c m).card + m*((fun {k : ℕ} (a : Fin k → ℤ) (c : ℕ) => (show Finset (Fin k) from by classical exact ((fun {k : ℕ} (a : Fin k → ℤ) (c : ℕ) => (show Finset (Fin k) from by classical exact Finset.univ.filter (fun i => (c : ℤ) ≤ a i ∧ a i < 2*(c : ℤ) ∧ (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1) a i.val))) a c).filter (fun i => ¬ (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1) a (i.val+1)))) a c).card + m := by
  let unitAt := (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1)
  let starts := (fun {k : ℕ} (a : Fin k → ℤ) (c : ℕ) => (show Finset (Fin k) from by classical exact Finset.univ.filter (fun i => (c : ℤ) ≤ a i ∧ a i < 2*(c : ℤ) ∧ unitAt a i.val)))
  let ends := (fun {k : ℕ} (a : Fin k → ℤ) (c : ℕ) => (show Finset (Fin k) from by classical exact (starts a c).filter (fun i => ¬ unitAt a (i.val+1))))
  let longStarts := (fun {k : ℕ} (a : Fin k → ℤ) (c m : ℕ) => (show Finset (Fin k) from by classical exact (starts a c).filter (fun i => ∀ t < m, unitAt a (i.val+t))))
  change ((starts a c).card ≤ (longStarts a c m).card + m*(ends a c).card + m)
  classical
  have hmpos : 0 < m := hm
  let S := starts a c \ longStarts a c m
  have datum (i : S) : ∃ (s : ℕ) (j : Fin k), s < m ∧ j.val=i.val.val+s ∧
      unitAt a j.val ∧ ¬unitAt a (j.val+1) ∧ a j=a i.val+(s : ℤ) :=
    short_start_data a c m i.val (Finset.mem_sdiff.mp i.property).1
      (Finset.mem_sdiff.mp i.property).2
  choose s j hs hj hju hjend hjvalue using datum
  have hsStart (i : S) : (c : ℤ)≤a i.val ∧ a i.val<2*(c : ℤ) ∧ unitAt a i.val.val := by
    have h := (Finset.mem_sdiff.mp i.property).1
    simpa only [starts,Finset.mem_filter,Finset.mem_univ,true_and] using h
  have endpoint (i : S) (h : a (j i)<2*(c : ℤ)) : j i ∈ ends a c := by
    have hs0 := (hsStart i).1
    have hv := hjvalue i
    have hstart : j i∈starts a c := by
      unfold starts
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨by omega,h,hju i⟩⟩
    unfold ends
    exact Finset.mem_filter.mpr ⟨hstart,hjend i⟩
  let gap (i : S) : ℤ := 2*(c : ℤ)-1-a i.val
  have gap_nonneg (i : S) : 0≤gap i := by
    have h := (hsStart i).2.1
    dsimp [gap]
    omega
  have gap_bound (i : S) (h : ¬a (j i)<2*(c : ℤ)) : (gap i).toNat < m := by
    have hv := hjvalue i
    have hsi := hs i
    have hgap := Int.toNat_of_nonneg (gap_nonneg i)
    have hgval : gap i = 2*(c : ℤ)-1-a i.val := rfl
    omega
  let F : S → (↥(ends a c) × Fin m) ⊕ Fin m := fun i =>
    if h : a (j i)<2*(c : ℤ) then Sum.inl (⟨j i,endpoint i h⟩,⟨s i,hs i⟩)
      else Sum.inr ⟨(gap i).toNat,gap_bound i h⟩
  have hinj : Function.Injective F := by
    intro i i' h
    by_cases hi : a (j i)<2*(c : ℤ)
    · by_cases hi' : a (j i')<2*(c : ℤ)
      · simp only [F,dif_pos hi,dif_pos hi'] at h
        have ep := Sum.inl.inj h
        have hjEq := congrArg (fun p : ↥(ends a c) × Fin m => p.1.val) ep
        have hsEq := congrArg (fun p : ↥(ends a c) × Fin m => p.2.val) ep
        have hjv := hj i
        have hjv' := hj i'
        have hval := congrArg Fin.val hjEq
        apply Subtype.ext
        apply Fin.ext
        dsimp at hval hsEq
        omega
      · simp [F,hi,hi'] at h
    · by_cases hi' : a (j i')<2*(c : ℤ)
      · simp [F,hi,hi'] at h
      · simp only [F,dif_neg hi,dif_neg hi'] at h
        have eq := congrArg Fin.val (Sum.inr.inj h)
        have hi0 := Int.toNat_of_nonneg (gap_nonneg i)
        have hi0' := Int.toNat_of_nonneg (gap_nonneg i')
        have ea : a i.val=a i'.val := by
          dsimp [gap] at eq hi0 hi0'
          omega
        exact Subtype.ext (ha.injective ea)
  have hcard := Fintype.card_le_of_injective F hinj
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at hcard
  have hlongSub : longStarts a c m ⊆ starts a c := by
    unfold longStarts
    exact Finset.filter_subset _ _
  have hsum : S.card+(longStarts a c m).card=(starts a c).card :=
    Finset.card_sdiff_add_card_eq_card hlongSub
  have hmul : (ends a c).card*m=m*(ends a c).card := Nat.mul_comm _ _
  omega

end E357

namespace E357

open Finset

/-- An odd interval centered in a unit run has sum equal to its length times its middle term. -/
theorem centered_interval {k : ℕ} (a : Fin k → ℤ) (i : Fin k) (M d : ℕ) (hd : d ≤ M)
    (hr : ∀ t < 2*M+1, (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1) a (i.val+t)) :
    ∃ J : Finset (Fin k), (J : Set (Fin k)).OrdConnected ∧ J.card = 2*d+1 ∧
      J.sum a = (2*(d : ℤ)+1)*(a i+(M : ℤ)) := by
  classical
  obtain ⟨last, _⟩ := hr (2*M) (by omega)
  let s := M-d
  have hs : s+d=M := by dsimp [s]; omega
  let u : Fin (2*d+1) ↪ Fin k :=
    ⟨fun t => ⟨i.val+(s+t.val), by have := t.isLt; omega⟩,
     fun v w eq => Fin.ext (by have h := congrArg Fin.val eq; change i.val+(s+v.val)=i.val+(s+w.val) at h; omega)⟩
  let J := (Finset.univ : Finset (Fin (2*d+1))).map u
  have member (j : Fin k) : j ∈ J ↔ i.val+s ≤ j.val ∧ j.val < i.val+s+(2*d+1) := by
    constructor
    · intro hj
      obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hj
      change i.val+s ≤ i.val+(s+t.val) ∧ i.val+(s+t.val) < i.val+s+(2*d+1)
      have := t.isLt
      omega
    · rintro ⟨lo, hi⟩
      let t : Fin (2*d+1) := ⟨j.val-(i.val+s), by omega⟩
      apply Finset.mem_map.mpr
      exact ⟨t, Finset.mem_univ _, Fin.ext (by change i.val+(s+(j.val-(i.val+s)))=j.val; omega)⟩
  have connected : (J : Set (Fin k)).OrdConnected := by
    refine ⟨fun {x} hx {y} hy z hz => ?_⟩
    have h₁ := (member x).mp hx
    have h₂ := (member y).mp hy
    exact (member z).mpr ⟨le_trans h₁.1 hz.1,lt_of_le_of_lt hz.2 h₂.2⟩
  refine ⟨J,connected,by simp [J],?_⟩
  have value (t : Fin (2*d+1)) : a (u t) = a i + ((s+t.val : ℕ) : ℤ) := by
    have ht := t.isLt
    exact unit_chain_value a i (s+t.val) (fun j hj => hr j (by omega)) (by omega)
  have pair (t : Fin (2*d+1)) : a (u t) + a (u (Fin.revPerm t)) = 2*(a i+(M : ℤ)) := by
    rw [value,value]
    simp only [Fin.revPerm_apply,Fin.val_rev]
    have := t.isLt
    omega
  have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun t _ => pair t)
  have revSum : (∑ t : Fin (2*d+1), a (u (Fin.revPerm t))) = ∑ t : Fin (2*d+1), a (u t) :=
    Equiv.sum_comp (Fin.revPerm : Fin (2*d+1) ≃ Fin (2*d+1)) (fun t => a (u t))
  rw [Finset.sum_add_distrib,revSum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at eq
  change (Finset.univ.map u).sum a = _
  rw [Finset.sum_map]
  push_cast at eq
  linarith

theorem centers_properties {k : ℕ} (a : Fin k → ℤ) (ha : StrictMono a)
    (distinct : Erdos357.HasDistinctSums a) (c M : ℕ) (hc : 1 ≤ c) (hM : M ≤ c) :
    ((fun {k : ℕ} (a : Fin k → ℤ) (c M : ℕ) => (show Finset ℕ from by classical exact ((fun {k : ℕ} (a : Fin k → ℤ) (c m : ℕ) => (show Finset (Fin k) from by classical exact ((fun {k : ℕ} (a : Fin k → ℤ) (c : ℕ) => (show Finset (Fin k) from by classical exact Finset.univ.filter (fun i => (c : ℤ) ≤ a i ∧ a i < 2*(c : ℤ) ∧ (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1) a i.val))) a c).filter (fun i => ∀ t < m, (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1) a (i.val+t)))) a c (2*M+1)).image (fun i => (a i+(M : ℤ)).toNat))) a c M).card = ((fun {k : ℕ} (a : Fin k → ℤ) (c m : ℕ) => (show Finset (Fin k) from by classical exact ((fun {k : ℕ} (a : Fin k → ℤ) (c : ℕ) => (show Finset (Fin k) from by classical exact Finset.univ.filter (fun i => (c : ℤ) ≤ a i ∧ a i < 2*(c : ℤ) ∧ (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1) a i.val))) a c).filter (fun i => ∀ t < m, (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1) a (i.val+t)))) a c (2*M+1)).card ∧
    (∀ x ∈ (fun {k : ℕ} (a : Fin k → ℤ) (c M : ℕ) => (show Finset ℕ from by classical exact ((fun {k : ℕ} (a : Fin k → ℤ) (c m : ℕ) => (show Finset (Fin k) from by classical exact ((fun {k : ℕ} (a : Fin k → ℤ) (c : ℕ) => (show Finset (Fin k) from by classical exact Finset.univ.filter (fun i => (c : ℤ) ≤ a i ∧ a i < 2*(c : ℤ) ∧ (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1) a i.val))) a c).filter (fun i => ∀ t < m, (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1) a (i.val+t)))) a c (2*M+1)).image (fun i => (a i+(M : ℤ)).toNat))) a c M, 1 ≤ x ∧ x ≤ 3*c) ∧
    (∀ x ∈ (fun {k : ℕ} (a : Fin k → ℤ) (c M : ℕ) => (show Finset ℕ from by classical exact ((fun {k : ℕ} (a : Fin k → ℤ) (c m : ℕ) => (show Finset (Fin k) from by classical exact ((fun {k : ℕ} (a : Fin k → ℤ) (c : ℕ) => (show Finset (Fin k) from by classical exact Finset.univ.filter (fun i => (c : ℤ) ≤ a i ∧ a i < 2*(c : ℤ) ∧ (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1) a i.val))) a c).filter (fun i => ∀ t < m, (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1) a (i.val+t)))) a c (2*M+1)).image (fun i => (a i+(M : ℤ)).toNat))) a c M, ∀ y ∈ (fun {k : ℕ} (a : Fin k → ℤ) (c M : ℕ) => (show Finset ℕ from by classical exact ((fun {k : ℕ} (a : Fin k → ℤ) (c m : ℕ) => (show Finset (Fin k) from by classical exact ((fun {k : ℕ} (a : Fin k → ℤ) (c : ℕ) => (show Finset (Fin k) from by classical exact Finset.univ.filter (fun i => (c : ℤ) ≤ a i ∧ a i < 2*(c : ℤ) ∧ (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1) a i.val))) a c).filter (fun i => ∀ t < m, (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1) a (i.val+t)))) a c (2*M+1)).image (fun i => (a i+(M : ℤ)).toNat))) a c M, ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ M →
      ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ M → p*x=q*y → x=y) := by
  let unitAt := (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1)
  let starts := (fun {k : ℕ} (a : Fin k → ℤ) (c : ℕ) => (show Finset (Fin k) from by classical exact Finset.univ.filter (fun i => (c : ℤ) ≤ a i ∧ a i < 2*(c : ℤ) ∧ unitAt a i.val)))
  let longStarts := (fun {k : ℕ} (a : Fin k → ℤ) (c m : ℕ) => (show Finset (Fin k) from by classical exact (starts a c).filter (fun i => ∀ t < m, unitAt a (i.val+t))))
  let centers := (fun {k : ℕ} (a : Fin k → ℤ) (c M : ℕ) => (show Finset ℕ from by classical exact (longStarts a c (2*M+1)).image (fun i => (a i+(M : ℤ)).toNat)))
  change ((centers a c M).card = (longStarts a c (2*M+1)).card ∧
    (∀ x ∈ centers a c M, 1 ≤ x ∧ x ≤ 3*c) ∧
    (∀ x ∈ centers a c M, ∀ y ∈ centers a c M, ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ M →
      ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ M → p*x=q*y → x=y))
  classical
  let S := longStarts a c (2*M+1)
  have facts (i : Fin k) (hi : i ∈ S) :
      (c : ℤ) ≤ a i ∧ a i < 2*(c : ℤ) ∧ ∀ t < 2*M+1, unitAt a (i.val+t) := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
    obtain ⟨_,lo,up,_⟩ := Finset.mem_filter.mp (show i ∈ starts a c from h₁)
    exact ⟨lo,up,h₂⟩
  constructor
  · apply Finset.card_image_of_injOn
    intro i hi j hj eq
    have h₁ := (facts i hi).1
    have h₂ := (facts j hj).1
    apply ha.injective
    change (a i+(M:ℤ)).toNat = (a j+(M:ℤ)).toNat at eq
    omega
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨lo,up,_⟩ := facts i hi
    omega
  · intro x hx y hy p hp hp3 hpM q hq hq3 hqM eq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨d,hd⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨e,he⟩ := hq.odd_of_ne_two (by omega)
    obtain ⟨loi,_,hri⟩ := facts i hi
    obtain ⟨loj,_,hrj⟩ := facts j hj
    obtain ⟨I,hI,nI,sumI⟩ := centered_interval a i M d (by omega) hri
    obtain ⟨J,hJ,nJ,sumJ⟩ := centered_interval a j M e (by omega) hrj
    have hiZ : ((a i+(M:ℤ)).toNat : ℤ) = a i+M := Int.toNat_of_nonneg (by omega)
    have hjZ : ((a j+(M:ℤ)).toNat : ℤ) = a j+M := Int.toNat_of_nonneg (by omega)
    have sumEq : I.sum a = J.sum a := by
      have eZ := congrArg (fun v : ℕ => (v:ℤ)) eq
      simp only [Nat.cast_mul,hiZ,hjZ] at eZ
      rw [sumI,sumJ]
      simpa only [hd,he,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using eZ
    have IJ : I=J := distinct (show (I : Set (Fin k)).OrdConnected from hI)
      (show (J : Set (Fin k)).OrdConnected from hJ) sumEq
    have lengths := congrArg Finset.card IJ
    have pq : p=q := by omega
    rw [← pq] at eq
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) eq

end E357

end Erdos357DyadicRunEndsR1Support

namespace OMA.R_Erdos357_erdos_357_parts_i_R1_H1_R1

open Finset Erdos357DyadicRunEndsR1Support.E357

/-- Final unit jumps of maximal runs consisting of exactly two terms. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ c : ℕ, C ≤ c → ∀ (k : ℕ) (a : Fin k → ℤ),
    StrictMono a → Erdos357.HasDistinctSums a →
    ((univ.filter (fun i : Fin k => (c : ℤ) ≤ a i ∧ a i < 2*(c : ℤ) ∧
      (∃ h : i.val+1 < k, a ⟨i.val+1,h⟩ = a i+1) ∧
      (¬ ∃ h : i.val+1+1 < k, a ⟨i.val+1+1,h⟩ = a ⟨i.val+1,by omega⟩+1) ∧
      ¬ (0 < i.val ∧ a i = a ⟨i.val-1,by have := i.isLt; omega⟩+1))).card : ℝ) ≤ ε*c

/-- Final unit jumps of maximal runs consisting of at least three terms. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ c : ℕ, C ≤ c → ∀ (k : ℕ) (a : Fin k → ℤ),
    StrictMono a → Erdos357.HasDistinctSums a →
    ((univ.filter (fun i : Fin k => (c : ℤ) ≤ a i ∧ a i < 2*(c : ℤ) ∧
      (∃ h : i.val+1 < k, a ⟨i.val+1,h⟩ = a i+1) ∧
      (¬ ∃ h : i.val+1+1 < k, a ⟨i.val+1+1,h⟩ = a ⟨i.val+1,by omega⟩+1) ∧
      (0 < i.val ∧ a i = a ⟨i.val-1,by have := i.isLt; omega⟩+1))).card : ℝ) ≤ ε*c

theorem main : H1 → H2 → OMA.R_Erdos357_erdos_357_parts_i_R1.H1 := by
  let unitAt := (fun {k : ℕ} (a : Fin k → ℤ) (n : ℕ) => ∃ h : n + 1 < k, a ⟨n + 1, h⟩ = a ⟨n, by omega⟩ + 1)
  let starts := (fun {k : ℕ} (a : Fin k → ℤ) (c : ℕ) => (show Finset (Fin k) from by classical exact Finset.univ.filter (fun i => (c : ℤ) ≤ a i ∧ a i < 2*(c : ℤ) ∧ unitAt a i.val)))
  let ends := (fun {k : ℕ} (a : Fin k → ℤ) (c : ℕ) => (show Finset (Fin k) from by classical exact (starts a c).filter (fun i => ¬ unitAt a (i.val+1))))
  let longStarts := (fun {k : ℕ} (a : Fin k → ℤ) (c m : ℕ) => (show Finset (Fin k) from by classical exact (starts a c).filter (fun i => ∀ t < m, unitAt a (i.val+t))))
  let centers := (fun {k : ℕ} (a : Fin k → ℤ) (c M : ℕ) => (show Finset ℕ from by classical exact (longStarts a c (2*M+1)).image (fun i => (a i+(M : ℤ)).toNat)))
  classical
  intro isolated extended ε hε
  obtain ⟨M,C₀,hM,sparse⟩ := sparse_centers (ε/4) (by positivity)
  let m := 2*M+1
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmℝ : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let η := ε/(8*m)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨C₁,h₁⟩ := isolated η hη
  obtain ⟨C₂,h₂⟩ := extended η hη
  obtain ⟨T,hT⟩ := exists_nat_gt (4*(m:ℝ)/ε)
  refine ⟨max C₀ (max C₁ (max C₂ (max M (max 1 T)))),?_⟩
  intro c hc k a ha distinct
  have hc₀ : C₀ ≤ c := by omega
  have hc₁ : C₁ ≤ c := by omega
  have hc₂ : C₂ ≤ c := by omega
  have hcM : M ≤ c := by omega
  have hc1 : 1 ≤ c := by omega
  have hcT : T ≤ c := by omega
  obtain ⟨same,positive,collision⟩ := centers_properties a ha distinct c M hc1 hcM
  have small := sparse c hc₀ (centers a c M) positive collision
  rw [same] at small
  let previous (i : Fin k) : Prop :=
    0 < i.val ∧ a i = a ⟨i.val-1,by have := i.isLt; omega⟩+1
  have isolatedCount : (((ends a c).filter fun i => ¬ previous i).card : ℝ) ≤ η*c := by
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (fun i hi => ?_))) (h₁ c hc₁ k a ha distinct)
    obtain ⟨isEnd,prior⟩ := Finset.mem_filter.mp hi
    obtain ⟨isStart,noNext⟩ := Finset.mem_filter.mp (show i ∈ ends a c from isEnd)
    obtain ⟨_,lo,up,jump⟩ := Finset.mem_filter.mp (show i ∈ starts a c from isStart)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lo,up,jump,noNext,prior⟩
  have extendedCount : (((ends a c).filter previous).card : ℝ) ≤ η*c := by
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (fun i hi => ?_))) (h₂ c hc₂ k a ha distinct)
    obtain ⟨isEnd,prior⟩ := Finset.mem_filter.mp hi
    obtain ⟨isStart,noNext⟩ := Finset.mem_filter.mp (show i ∈ ends a c from isEnd)
    obtain ⟨_,lo,up,jump⟩ := Finset.mem_filter.mp (show i ∈ starts a c from isStart)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lo,up,jump,noNext,prior⟩
  have partition := Finset.card_filter_add_card_filter_not (s:=ends a c) previous
  have ecard : ((ends a c).card : ℝ) ≤ 2*η*c := by
    have pr := congrArg (fun n : ℕ => (n:ℝ)) partition
    push_cast at pr
    linarith
  have count := count_by_ends a ha c m hm
  have countℝ : ((starts a c).card : ℝ) ≤ ((longStarts a c m).card : ℝ)+m*((ends a c).card:ℝ)+m :=
    by exact_mod_cast count
  have hne : (8*(m:ℝ)) ≠ 0 := by positivity
  have scale : η*(8*(m:ℝ))=ε := div_mul_cancel₀ _ hne
  have rescale : (m:ℝ)*(2*η*c) = ε/4*c := by rw [←scale]; ring
  have threshold : (m:ℝ) ≤ ε/4*c := by
    have hT' := (div_lt_iff₀ hε).mp hT
    have hcT' : (T:ℝ) ≤ c := by exact_mod_cast hcT
    nlinarith [mul_le_mul_of_nonneg_right hcT' hε.le]
  apply le_trans (b:=((starts a c).card:ℝ))
  · refine Nat.cast_le.mpr (Finset.card_le_card (fun i hi => ?_))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  calc
    _ ≤ ((longStarts a c m).card:ℝ)+m*((ends a c).card:ℝ)+m := countℝ
    _ ≤ ε/4*c + (m:ℝ)*(2*η*c) + ε/4*c := by
      exact add_le_add (add_le_add small (mul_le_mul_of_nonneg_left ecard hmℝ.le)) threshold
    _ ≤ ε*c := by rw [rescale]; nlinarith [mul_nonneg hε.le (Nat.cast_nonneg c)]

end OMA.R_Erdos357_erdos_357_parts_i_R1_H1_R1
