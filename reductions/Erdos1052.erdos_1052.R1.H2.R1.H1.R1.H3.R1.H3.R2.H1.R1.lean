import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R2.H1
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R2_H1_R1

-- Choose the greatest prime p with composite (p+1)/2 and the last consecutive
-- prime t = 2^k*(p-1)+1 of its chain inside n. No prime r of n has t | r+1.
-- Hence every supplier r^e of t has a nonlinear rank d = ord_t(r²) > 1,
-- with e/d odd, t | r^d+1 and 2d | t-1. Either d is a power of two or
-- some odd prime divides both d and p-1. In the dyadic case with r=2,
-- a bound on the rank exponent j suffices since t divides the Fermat number.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R2 (chain_stop)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)


private theorem tower {n p : ℕ} (hp : p ∈ n.primeFactors) (hl : 3 < p) :
    ∃ k < p-1, (∀ i ≤ k, (2^i * (p-1) + 1) ∈ n.primeFactors) ∧ (2^(k+1) * (p-1) + 1) ∉ n.primeFactors := by
  classical
  let T := (Finset.range p).filter fun k => ∀ i ≤ k, (2^i * (p-1) + 1) ∈ n.primeFactors
  have h0 : 0 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
    intro i hi
    have : i = 0 := by omega
    simpa [this, Nat.sub_add_cancel (by omega : 1 ≤ p)] using hp⟩
  let k := T.max' ⟨0,h0⟩
  have hc := (Finset.mem_filter.mp (T.max'_mem ⟨0,h0⟩)).2
  have hk := chain_stop (Nat.prime_of_mem_primeFactors hp) (by omega)
    (fun i hi => Nat.prime_of_mem_primeFactors (hc i hi))
  refine ⟨k,hk,hc,?_⟩
  intro hnext
  have hmem : k+1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [k] at *; omega), by
    intro i hi
    by_cases h : i ≤ k
    · exact hc i h
    · simpa [show i=k+1 by omega] using hnext⟩
  have : k+1 ≤ k := Finset.le_max' T _ hmem
  omega

private theorem no_linear {n p k r : ℕ} (pl : 3 < p) (rm : r ∈ n.primeFactors)
    (mx : ∀ a ∈ n.primeFactors, 3 < a → ¬ ((a+1)/2).Prime → a ≤ p)
    (tm : (2^k * (p-1) + 1) ∈ n.primeFactors) (stop : (2^(k+1) * (p-1) + 1) ∉ n.primeFactors) :
    ¬ (2^k * (p-1) + 1) ∣ 1+r := by
  let t := (2^k * (p-1) + 1)
  have tp : t.Prime := Nat.prime_of_mem_primeFactors tm
  have pt : p ≤ t := by
    have h := Nat.mul_le_mul_right (p-1) (Nat.one_le_pow k 2 (by decide))
    dsimp [t]; omega
  intro hd
  change t ∣ 1+r at hd
  have tr := Nat.le_of_dvd (by omega : 0 < 1+r) hd
  have rp := Nat.prime_of_mem_primeFactors rm
  have ro := rp.eq_two_or_odd
  have hh : 1+r = 2*((r+1)/2) := by omega
  have half : t ∣ (r+1)/2 := by
    rw [hh] at hd
    exact (tp.dvd_mul.mp hd).resolve_left (fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega)
  have := Nat.le_of_dvd (by omega : 0 < (r+1)/2) half
  have hprime : ((r+1)/2).Prime := by
    by_contra h
    have := mx r rm (by omega) h
    omega
  have heq := (Nat.prime_dvd_prime_iff_eq tp hprime).mp half
  have hr : (2^(k+1) * (p-1) + 1) = r := by
    change 2^k * (p-1) + 1 = (r+1)/2 at heq
    rw [pow_succ, Nat.mul_right_comm (2^k) 2 (p-1)]
    omega
  exact stop (hr ▸ rm)

private theorem rank {r t e : ℕ} (tp : t.Prime) (tl : 3 < t) (ep : 0 < e)
    (source : t ∣ 1+r^e) (nonlinear : ¬ t ∣ 1+r) :
    ∃ d m : ℕ, 1 < d ∧ Odd m ∧ e = d*m ∧
      orderOf ((r : ZMod t)^2) = d ∧ t ∣ 1+r^d ∧ 2*d ∣ t-1 := by
  letI : Fact t.Prime := ⟨tp⟩
  let x : ZMod t := r
  have sign : x^e = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr source
    push_cast at z
    change (r : ZMod t)^e = -1
    linear_combination z
  have two : (2 : ZMod t) ≠ 0 := by
    change ((2 : ℕ) : ZMod t) ≠ 0
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    omega
  have diff : (1 : ZMod t) ≠ -1 := fun h => two (by linear_combination h)
  have xn : x ≠ 0 := by
    rintro h
    rw [h,zero_pow ep.ne'] at sign
    exact (neg_ne_zero.mpr one_ne_zero) sign.symm
  let d := orderOf (x^2)
  have ed : d ∣ e := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul, Nat.mul_comm, pow_mul, sign]
    norm_num
  obtain ⟨m,hm⟩ := ed
  have dp : 0 < d := Nat.pos_of_dvd_of_pos (Dvd.intro m hm.symm) ep
  have square : (x^d)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_orderOf_eq_one _
  have minus : x^d = -1 := by
    rcases sq_eq_one_iff.mp square with h|h
    · exfalso
      rw [hm,pow_mul,h,one_pow] at sign
      exact diff sign
    · exact h
  have dl : 1 < d := by
    by_contra! h
    have h1 : d=1 := by omega
    rw [h1,pow_one] at minus
    apply nonlinear
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    change 1+x=0
    rw [minus]; ring
  have mo : Odd m := by
    rcases Nat.even_or_odd m with ⟨j,hj⟩|ho
    · exfalso
      rw [hm,pow_mul,minus,hj,pow_add,← sq,← pow_mul, Nat.mul_comm, pow_mul] at sign
      norm_num at sign
      exact diff sign
    · exact ho
  have hdiv : t ∣ 1+r^d := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    change 1+x^d=0
    rw [minus]; ring
  have todd :=  tp.eq_two_or_odd
  have heq : t-1 = 2*((t-1)/2) := by omega
  have half : d ∣ (t-1)/2 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul, ← heq]
    exact ZMod.pow_card_sub_one_eq_one xn
  exact ⟨d,m,dl,mo,hm,rfl,hdiv,by rw [heq]; exact Nat.mul_dvd_mul_left 2 half⟩

-- A short orbit modulo an auxiliary prime forces a divisor of the chain base minus one.
private theorem orbit_sieve {n p k l : ℕ} (pl : l < p) (pp : 1 ≤ p) (ll : 1 < l)
    (chain : ∀ i ≤ k, 2^i * (p-1) + 1 ∈ n.primeFactors)
    (length : l-2 ≤ k)
    (covering : ∀ a : Fin l, a.val ≠ 0 → ∃ j : Fin (l-1), (2^j.val * a.val + 1) % l = 0) :
    l ∣ p-1 := by
  by_contra h
  let a : Fin l := ⟨(p-1)%l, Nat.mod_lt _ (by omega)⟩
  obtain ⟨j,hj⟩ := covering a (fun hz => h (Nat.dvd_of_mod_eq_zero hz))
  have ji := j.isLt
  have prime := Nat.prime_of_mem_primeFactors (chain j.val (by omega))
  have eqm : a.val ≡ p-1 [MOD l] := Nat.mod_modEq _ _
  have lifted := (eqm.mul_left (2^j.val)).add_right 1
  have hd : l ∣ 2^j.val * (p-1) + 1 :=
    (lifted.dvd_iff (dvd_refl l)).mp (Nat.dvd_of_mod_eq_zero hj)
  have val := (Nat.dvd_prime prime).mp hd
  have := Nat.mul_le_mul_right (p-1) (Nat.one_le_pow j.val 2 (by decide))
  omega

private theorem short_sieve {n p k : ℕ} (pl : 19 < p)
    (hc : ∀ i ≤ k, 2^i * (p-1) + 1 ∈ n.primeFactors) :
    (1 ≤ k → 3 ∣ p-1) ∧ (3 ≤ k → 15 ∣ p-1) ∧ (9 ≤ k → 165 ∣ p-1) ∧
    (11 ≤ k → 2145 ∣ p-1) ∧ (17 ≤ k → 40755 ∣ p-1) := by
  have h3 (h : 1 ≤ k) := orbit_sieve (l := 3) (by omega) (by omega) (by decide) hc h (by decide)
  have h5 (h : 3 ≤ k) := orbit_sieve (l := 5) (by omega) (by omega) (by decide) hc h (by decide)
  have h11 (h : 9 ≤ k) := orbit_sieve (l := 11) (by omega) (by omega) (by decide) hc h (by decide)
  have h13 (h : 11 ≤ k) := orbit_sieve (l := 13) (by omega) (by omega) (by decide) hc h (by decide)
  have h19 (h : 17 ≤ k) := orbit_sieve (l := 19) (by omega) (by omega) (by decide) hc h (by decide)
  have a (h : 3 ≤ k) := (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 5) (h3 (by omega)) (h5 h))
  have b (h : 9 ≤ k) := (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 15 11) (a (by omega)) (h11 h))
  have c (h : 11 ≤ k) := (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 165 13) (b (by omega)) (h13 h))
  have d (h : 17 ≤ k) := (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2145 19) (c (by omega)) (h19 h))
  exact ⟨h3,a,b,c,d⟩

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) →
    ∀ p ∈ n.primeFactors, 19 < p → ¬ ((p+1)/2).Prime →
    ∀ k < p-1, (∀ i ≤ k, 2^i*(p-1)+1 ∈ n.primeFactors) →
    2^(k+1)*(p-1)+1 ∉ n.primeFactors →
    ((1 ≤ k → 3 ∣ p-1) ∧ (3 ≤ k → 15 ∣ p-1) ∧ (9 ≤ k → 165 ∣ p-1) ∧
      (11 ≤ k → 2145 ∣ p-1) ∧ (17 ≤ k → 40755 ∣ p-1)) →
    let t := 2^k*(p-1)+1
    ∀ j m : ℕ, 0 < j → Odd m → n.factorization 2 = 2^j*m →
      orderOf ((2 : ZMod t)^2) = 2^j → t ∣ 1+2^(2^j) → 2*2^j ∣ t-1 → j ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) →
    ∀ p ∈ n.primeFactors, 19 < p → ¬ ((p+1)/2).Prime →
    ∀ k < p-1, (∀ i ≤ k, 2^i*(p-1)+1 ∈ n.primeFactors) →
    2^(k+1)*(p-1)+1 ∉ n.primeFactors →
    ((1 ≤ k → 3 ∣ p-1) ∧ (3 ≤ k → 15 ∣ p-1) ∧ (9 ≤ k → 165 ∣ p-1) ∧
      (11 ≤ k → 2145 ∣ p-1) ∧ (17 ≤ k → 40755 ∣ p-1)) →
    let t := 2^k*(p-1)+1
    ∀ r ∈ S, ∀ j m : ℕ, 0 < j → Odd m → n.factorization r = 2^j*m →
      orderOf ((r : ZMod t)^2) = 2^j → t ∣ 1+r^(2^j) → 2*2^j ∣ t-1 → p ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) →
    ∀ p ∈ n.primeFactors, 19 < p → ¬ ((p+1)/2).Prime →
    ∀ k < p-1, (∀ i ≤ k, 2^i*(p-1)+1 ∈ n.primeFactors) →
    2^(k+1)*(p-1)+1 ∉ n.primeFactors →
    ((1 ≤ k → 3 ∣ p-1) ∧ (3 ≤ k → 15 ∣ p-1) ∧ (9 ≤ k → 165 ∣ p-1) ∧
      (11 ≤ k → 2145 ∣ p-1) ∧ (17 ≤ k → 40755 ∣ p-1)) →
    let t := 2^k*(p-1)+1
    ∀ r ∈ n.primeFactors, (r = 2 ∨ r ∈ S) →
    ∀ d m l : ℕ, l.Prime → l ≠ 2 → l ∣ d → l ∣ p-1 → Odd m →
      n.factorization r = d*m → orderOf ((r : ZMod t)^2) = d →
      t ∣ 1+r^d → 2*d ∣ t-1 → p ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R2.H1 := by
  classical
  rintro ⟨J,hJ⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max (max 19 (1+2^(2^J))) (max B C), ?_⟩
  intro n hn S hS hs hbad h3 ha hq u um ul ub
  let P := n.primeFactors.filter fun p => 3 < p ∧ ¬ ((p+1)/2).Prime
  have uP : u ∈ P := Finset.mem_filter.mpr ⟨um,ul,ub⟩
  let p := P.max' ⟨u,uP⟩
  have hu : u ≤ p := Finset.le_max' P _ uP
  by_cases pl : 19 < p
  · have pm := (Finset.mem_filter.mp (P.max'_mem ⟨u,uP⟩)).1
    have pb := (Finset.mem_filter.mp (P.max'_mem ⟨u,uP⟩)).2.2
    have mx : ∀ a ∈ n.primeFactors, 3 < a → ¬ ((a+1)/2).Prime → a ≤ p :=
      fun a am al ab => Finset.le_max' P a (Finset.mem_filter.mpr ⟨am,al,ab⟩)
    obtain ⟨k,hk,chain,stop⟩ := tower (p := p) pm (by omega)
    let t := 2^k*(p-1)+1
    have tm : t ∈ n.primeFactors := chain k le_rfl
    have tp := Nat.prime_of_mem_primeFactors tm
    have pt : p ≤ t := by
      have := Nat.mul_le_mul_right (p-1) (Nat.one_le_pow k 2 (by decide))
      dsimp [t]; omega
    have td := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors tm) 2
    rw [← prod_eq_two_mul hn] at td
    obtain ⟨r,rm,source⟩ := (Prime.dvd_finsetProd_iff tp.prime _).mp td
    have nl := no_linear (by omega : 3 < p) rm mx tm stop
    obtain ⟨d,m,dl,mo,em,rankEq,negDiv,period⟩ :=
      rank tp (by omega) (fact_pos rm) source nl
    have rs : r = 2 ∨ r ∈ S := by
      by_cases h : r=2
      · exact Or.inl h
      · right
        have ep := fact_pos rm
        have de : d ∣ n.factorization r := ⟨m,em⟩
        have := Nat.le_of_dvd ep de
        have rp := Nat.prime_of_mem_primeFactors rm
        exact (hS r).mpr ⟨rp,h,(rp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    have sieve := short_sieve pl chain
    by_cases mixed : ∃ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l ∣ d
    · obtain ⟨l,lp,l2,ld⟩ := mixed
      have ldiv := ld.trans ((dvd_mul_left d 2).trans period)
      change l ∣ 2^k*(p-1)+1-1 at ldiv
      rw [Nat.add_sub_cancel] at ldiv
      have lpbase := (lp.dvd_mul.mp ldiv).resolve_left (fun h =>
        l2 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).mp (lp.dvd_of_dvd_pow h)))
      have bound := hC n hn S hS hs hbad h3 ha hq p pm pl pb k hk chain stop sieve
        r rm rs d m l lp l2 ld lpbase mo em rankEq negDiv period
      exact (hu.trans bound).trans ((le_max_right B C).trans (le_max_right _ _))
    · have pure : d = 2^d.primeFactorsList.length :=
        Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun {l} lp ld => by
          by_contra h
          exact mixed ⟨l,lp,h,ld⟩)
      let j := d.primeFactorsList.length
      change d = 2^j at pure
      have jp : 0 < j := by
        by_contra! hz
        rw [show j=0 by omega, pow_zero] at pure
        omega
      rw [pure] at em rankEq negDiv period
      rcases rs with r2|rS
      · subst r
        have hj := hJ n hn S hS hs hbad h3 ha hq p pm pl pb k hk chain stop sieve
          j m jp mo em rankEq negDiv period
        have ht := Nat.le_of_dvd (by positivity : 0 < 1+2^(2^j)) negDiv
        have powLe := Nat.pow_le_pow_right (by decide : 0 < 2)
          (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
        exact (hu.trans (pt.trans (ht.trans (Nat.add_le_add_left powLe 1)))).trans
          ((le_max_right _ _).trans (le_max_left _ _))
      · have bound := hB n hn S hS hs hbad h3 ha hq p pm pl pb k hk chain stop sieve
          r rS j m jp mo em rankEq negDiv period
        exact (hu.trans bound).trans ((le_max_left B C).trans (le_max_right _ _))
  · exact (hu.trans (le_of_not_gt pl)).trans ((le_max_left _ _).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R2_H1_R1
