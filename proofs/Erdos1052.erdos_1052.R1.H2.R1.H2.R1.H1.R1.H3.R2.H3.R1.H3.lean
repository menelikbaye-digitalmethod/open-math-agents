import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1

/-! Finite successor chains for the two-prime kernel. -/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R2.H3.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R2.H3.R1
-- Credit: @asieke
-- H3 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,     (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →     (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →     ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →     128 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 607 ∣ n →     (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →     S.card = 2 → 59649589127497217 ^ 16 ∣ n →     (5704689200685129054721 ^ 8 ∣ n ∨ 407477800048937789623 ^ 4 ∣ n) →     ∃ R : ℕ, (R = 5704689200685129054721 ∨ R = 407477800048937789623) ∧ ∃ P : Finset ℕ,     (∀ p ∈ P, p.Prime ∧ 5057 ≤ p ∧ p % 3 = 1 ∧ p ≠ 59649589127497217 ∧ p ≠ R) ∧     (∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 →       q ∈ P ∨ q = 223 ∨ q = 3967 ∨ q = 607 ∨ q = 59649589127497217 ∨ q = R) ∧     (∀ q : ℕ, (q ∈ P ∨ q = 223 ∨ q = 3967 ∨ q = 607) → ∀ p₁ ∈ P, ∀ p₂ ∈ P,       q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂) ∧     (∀ q : ℕ, (q ∈ P ∨ q = 223 ∨ q = 3967 ∨ q = 607) → ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1) ∧     (((536977087 / 536870912 : ℚ) / ((1 + 1 / (2 : ℚ)^128) *       (1 + 1 / (59649589127497217 : ℚ)^2) * (1 + 1 / (R : ℚ)^2))) ≤ (∏ p ∈ P, ((p : ℚ) + 1) / (p : ℚ))) ∧     ((∏ p ∈ P, ((p : ℚ) + 1) / (p : ℚ)) ≤ 536977087 / 536870912)  -- Abstract packing obstruction: no unitary-perfect number, exponent or valuations in this leaf.

namespace HThreeTransfer

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2

def w (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
def weight (B : Finset ℕ) : ℚ := ∏ p ∈ B, w p
def topWeight (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
def free (B : Finset ℕ) := B.filter fun q => ∀ b ∈ B, ¬ q ∣ b+1

lemma w_one (p : ℕ) : 1 ≤ w p := by unfold w; linarith [show (0 : ℚ) ≤ 1 / (p : ℚ) by positivity]

lemma weight_one (B : Finset ℕ) : 1 ≤ weight B :=
  Finset.one_le_prod fun p _ => w_one p

lemma weight_mono {B A : Finset ℕ} (h : B ⊆ A) : weight B ≤ weight A :=
  Finset.prod_le_prod_of_subset_of_one_le h (fun p _ => zero_le_one.trans (w_one p))
    (fun p _ _ => w_one p)

structure Graph (A S : Finset ℕ) : Prop where
  primes : ∀ p ∈ A, p.Prime ∧ p ≠ 2
  large : ∀ q ∈ S, 1000000 ≤ q
  disj : ∀ q ∈ A, q ∉ S
  closed : ∀ p ∈ A, ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ S ∨ q ∈ A
  unique : ∀ q ∈ A, ∀ p ∈ A, ∀ b ∈ A, q ∣ p+1 → q ∣ b+1 → p = b
  simple : ∀ q ∈ A, ∀ p ∈ A, ¬ q*q ∣ p+1
  smooth : ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 1000000001/1000000000
  admiss : ∀ z ∈ S, z.Prime ∧ S.card + 3 ≤ z
  lower : 1999999999/1000000000 ≤ weight A
  upper : weight A ≤ 2

lemma mersenne_tail {M : Finset ℕ} {L : ℕ} (hL : 4 ≤ L)
    (hm : ∀ p ∈ M, L ≤ p ∧ ∃ k : ℕ, p+1 = 2^k) :
    ∏ p ∈ M, topWeight p ≤ ((L : ℚ)+1)/(L-3) := by
  apply tail_bound _ _ _ rfl hL (fun p hp => (hm p hp).1)
  intro p hp b hb hpb
  obtain ⟨k,hk⟩ := (hm p hp).2
  obtain ⟨j,hj⟩ := (hm b hb).2
  have hkj : k < j := by
    by_contra! h
    have := Nat.pow_le_pow_right (n:=2) (by decide) h
    omega
  have h := Nat.pow_le_pow_right (n:=2) (by decide) (show k+1 ≤ j from hkj)
  rw [pow_succ] at h
  omega

-- Bound the weight beyond a known subset B by following one odd divisor
-- of each successor.  At most one path can reach each unused prime of B.
lemma tail_estimate {A S B : Finset ℕ} (G : Graph A S) (sub : B ⊆ A)
    {L : ℕ} (hl : 4 ≤ L) (gap : ∀ p ∈ A \ B, L ≤ p) :
    weight A ≤ weight B * (topWeight L ^ (free B).card *
      (1000000001/1000000000 * (((L : ℚ)+1)/(L-3)))) := by
  classical
  let D := A \ B
  obtain ⟨g,hg⟩ := exists_child S
  have da : ∀ p ∈ D, p ∈ A := fun p hp => (Finset.mem_sdiff.mp hp).1
  have pos : ∀ p ∈ A, 0 < p := fun p hp => (G.primes p hp).1.pos
  have nonneg : ∀ p ∈ D, 0 ≤ topWeight p := by
    intro p hp
    exact (zero_le_one.trans (w_one p)).trans (one_add_le_B (G.primes p (da p hp)).1.two_le)
  have ga : ∀ p ∈ D, g p ≠ 1 → g p ∈ A := by
    intro p hp h
    obtain ⟨hq,h2,hs⟩ := (hg p).2.2.1 h
    exact (G.closed p (da p hp) _ hq h2 (hg p).1).resolve_left hs
  have dbl : ∀ p ∈ D, g p ∈ D → 2*g p ≤ p+1 := by
    intro p hp h
    exact two_mul_le (G.primes _ (da _ h)).1 (G.primes _ (da _ h)).2
      (G.primes _ (da _ hp)).1 (G.primes _ (da _ hp)).2 (hg p).1
  have path := path_bound g topWeight _ D rfl (fun p hp => pos _ (da _ hp))
    (fun p hp h => by have := dbl p hp h; have := (G.primes _ (da _ h)).1.two_le; omega)
    (fun p hp b hb h e => G.unique _ (da _ h) _ (da _ hp) _ (da _ hb) (hg p).1 (e ▸ (hg b).1))
    (fun p hp => one_add_le_B (G.primes _ (da _ hp)).1.two_le)
    (fun p hp h => B_step (G.primes _ (da _ h)).1.two_le (dbl p hp h))
  let T := D.filter fun p => g p ∉ D
  let F := T.filter fun p => g p ≠ 1
  let Z := T.filter fun p => ¬ g p ≠ 1
  have td : ∀ p ∈ T, p ∈ D := fun p hp => (Finset.mem_filter.mp hp).1
  have ff : ∀ p ∈ F, g p ∈ free B := by
    intro p hp
    obtain ⟨ht,h1⟩ := Finset.mem_filter.mp hp
    have hga := ga p (td p ht) h1
    have hgb : g p ∈ B := by
      by_contra h
      exact (Finset.mem_filter.mp ht).2 (Finset.mem_sdiff.mpr ⟨hga,h⟩)
    refine Finset.mem_filter.mpr ⟨hgb,?_⟩
    intro b hb hd
    have e := G.unique _ hga _ (da _ (td _ ht)) _ (sub hb) (hg p).1 hd
    exact (Finset.mem_sdiff.mp (td _ ht)).2 (e ▸ hb)
  have cardF : F.card ≤ (free B).card := Finset.card_le_card_of_injOn g ff (by
    intro p hp b hb e
    exact G.unique _ (sub (Finset.mem_filter.mp (ff p hp)).1) _
      (da _ (td _ (Finset.mem_filter.mp hp).1)) _ (da _ (td _ (Finset.mem_filter.mp hb).1))
      (hg p).1 (e ▸ (hg b).1))
  have oneL : 1 ≤ topWeight L := (w_one L).trans (one_add_le_B (by omega))
  have fbound : ∏ p ∈ F, topWeight p ≤ topWeight L ^ (free B).card := by
    calc _ ≤ ∏ _p ∈ F, topWeight L := Finset.prod_le_prod
            (fun p hp => nonneg _ (td _ (Finset.mem_filter.mp hp).1))
            (fun p hp => B_anti (by omega) (gap _ (td _ (Finset.mem_filter.mp hp).1)))
         _ = _ := Finset.prod_const _
         _ ≤ _ := pow_le_pow_right₀ oneL cardF
  let U := Z.filter fun p => (p+1) / 2^(p+1).factorization 2 ≠ 1
  let M := Z.filter fun p => ¬ (p+1) / 2^(p+1).factorization 2 ≠ 1
  have zd : ∀ p ∈ Z, p ∈ D := fun p hp => td _ (Finset.mem_filter.mp hp).1
  have ubound : ∏ p ∈ U, topWeight p ≤ 1000000001/1000000000 := by
    apply le_trans _ G.smooth
    apply nleaf_bound G.admiss
    intro p hp
    obtain ⟨hz,hn⟩ := Finset.mem_filter.mp hp
    have pp := G.primes p (da _ (zd p hz))
    exact ⟨by rcases pp.1.eq_two_or_odd with h|h <;> omega, hn,
      (hg p).2.1 (not_not.mp (Finset.mem_filter.mp hz).2)⟩
  have mbound : ∏ p ∈ M, topWeight p ≤ ((L : ℚ)+1)/(L-3) := by
    apply mersenne_tail hl
    intro p hp
    obtain ⟨hz,hm⟩ := Finset.mem_filter.mp hp
    refine ⟨gap p (zd p hz), (p+1).factorization 2, ?_⟩
    have e := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
    rwa [not_not.mp hm,mul_one,eq_comm] at e
  have nz : ∀ p ∈ Z, 0 ≤ topWeight p := fun p hp => nonneg _ (zd _ hp)
  have zbound := mul_le_mul ubound mbound
    (Finset.prod_nonneg (fun p (hp : p ∈ M) => nz _ (Finset.mem_filter.mp hp).1)) (by norm_num)
  change (∏ p ∈ U, topWeight p) * (∏ p ∈ M, topWeight p) ≤ _ at zbound
  rw [show (∏ p ∈ U, topWeight p) * (∏ p ∈ M, topWeight p) = ∏ p ∈ Z, topWeight p from
    Finset.prod_filter_mul_prod_filter_not ..] at zbound
  have tb := mul_le_mul fbound zbound (Finset.prod_nonneg nz) (pow_nonneg (zero_le_one.trans oneL) _)
  rw [show (∏ p ∈ F, topWeight p) * (∏ p ∈ Z, topWeight p) = ∏ p ∈ T, topWeight p from
    Finset.prod_filter_mul_prod_filter_not ..] at tb
  have e : weight B * weight D = weight A := by
    unfold weight
    rw [mul_comm]
    exact Finset.prod_sdiff sub
  rw [← e]
  exact mul_le_mul_of_nonneg_left (path.trans tb) (zero_le_one.trans (weight_one B))

-- For the least missing prime p, the odd part of p+1 is squarefree,
-- and every one of its prime factors lies in free B.
-- Generate possible successors from a binary power and a subset of unused primes.
-- The trial divisors discard composites encountered in these two finite searches.
def candidates (B : Finset ℕ) (lo L ex : ℕ) : Finset ℕ :=
  (Finset.range 20).biUnion fun k => ((free B).powerset.image
      (fun t => 2^k * (∏ q ∈ t, q) - 1)).filter
    fun p => lo < p ∧ p < L ∧ p ≠ ex ∧ p ∉ B ∧ weight B * w p ≤ 2 ∧
      ∀ d ∈ ([2,3,5,7,13,17,23,29,59,181] : List ℕ), d ∣ p → d = 1 ∨ d = p

lemma least_candidate {A S B : Finset ℕ} (G : Graph A S) (sub : B ⊆ A)
    {p lo L ex : ℕ} (hp : p ∈ A \ B) (least : ∀ b ∈ A \ B, p ≤ b)
    (hlo : lo < p) (hlt : p < L) (hL : L ≤ 500000) (he : p ≠ ex) :
    p ∈ candidates B lo L ex := by
  classical
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hp
  let k := (p+1).factorization 2
  let u := (p+1) / 2^k
  have hodd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two (by omega : p+1 ≠ 0)
  have hud : u ∣ p+1 := Nat.ordCompl_dvd _ _
  have hu : 2^k * u = p+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  have qfacts : ∀ q, q.Prime → q ∣ u → q ∈ A ∧ q ∈ free B := by
    intro q hq hqu
    have qd := hqu.trans hud
    have q2 : q ≠ 2 := fun e => hodd (e ▸ hqu)
    have qle := Nat.le_of_dvd (by omega : 0 < p+1) qd
    have qa := (G.closed _ ha _ hq q2 qd).resolve_left (fun h => by have := G.large _ h; omega)
    have qb : q ∈ B := by
      by_contra hn
      have := least q (Finset.mem_sdiff.mpr ⟨qa,hn⟩)
      have := two_mul_le hq q2 (G.primes _ ha).1 (G.primes _ ha).2 qd
      have := hq.two_le
      omega
    refine ⟨qa,Finset.mem_filter.mpr ⟨qb,?_⟩⟩
    intro b hb' hd
    exact hb (G.unique _ qa _ ha _ (sub hb') qd hd ▸ hb')
  have hsq : Squarefree u := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro q hq hd
    have hqu : q ∣ u := (dvd_mul_right q q).trans hd
    exact G.simple q (qfacts _ hq hqu).1 _ ha (hd.trans hud))
  have hpow : 2^k ≤ p+1 := Nat.le_of_dvd (by omega) ⟨u,hu.symm⟩
  have hk : k < 20 := by
    by_contra! h
    have := Nat.pow_le_pow_right (n:=2) (by decide) h
    norm_num at this
    omega
  have hprod : weight B * w p ≤ 2 := by
    have t := (weight_mono (Finset.insert_subset ha sub)).trans G.upper
    simpa [weight,Finset.prod_insert hb,mul_comm] using t
  apply Finset.mem_biUnion.mpr
  refine ⟨k,Finset.mem_range.mpr hk,Finset.mem_filter.mpr ⟨?_,hlo,hlt,he,hb,hprod,
    fun d _ hd => (Nat.dvd_prime (G.primes _ ha).1).mp hd⟩⟩
  apply Finset.mem_image.mpr
  refine ⟨u.primeFactors, Finset.mem_powerset.mpr (fun q hq =>
    (qfacts _ (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)).2), ?_⟩
  rw [Nat.prod_primeFactors_of_squarefree hsq,hu]
  omega

-- The weight deficit gives a trial cutoff. At every node the audit checks
-- the exact rational inequality needed to place the next prime below it.
def limit (B : Finset ℕ) : ℕ :=
  ⌈(2 * ((free B).card : ℚ) + 5) / (2 / weight B - 1)⌉₊ + 20

def audit : ℕ → Finset ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, B, lo, ex =>
    let L := limit B
    decide (4 ≤ L ∧ L ≤ 500000 ∧ weight B * (topWeight L ^ (free B).card *
      (1000000001/1000000000 * (((L : ℚ)+1)/(L-3)))) < 1999999999/1000000000) &&
      decide (∀ p ∈ candidates B lo L ex, audit fuel (insert p B) p ex = true)

lemma audited {A S : Finset ℕ} (G : Graph A S) {fuel B lo ex}
    (check : audit fuel B lo ex = true) (sub : B ⊆ A) (low : ∀ p ∈ A \ B, lo < p) :
    ex ∈ A := by
  classical
  induction fuel generalizing B lo with
  | zero => simp [audit] at check
  | succ fuel ih =>
    simp only [audit, Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨⟨hl,hu,hbad⟩,children⟩ := check
    by_contra miss
    have found : ∃ p ∈ A \ B, p < limit B := by
      by_contra! gap
      exact hbad.not_ge (G.lower.trans (tail_estimate G sub hl gap))
    obtain ⟨b,hb,hbl⟩ := found
    let D := A \ B
    have ne : D.Nonempty := ⟨b,hb⟩
    let p := D.min' ne
    have hp : p ∈ D := D.min'_mem ne
    have least : ∀ c ∈ D, p ≤ c := fun c hc => D.min'_le c hc
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hp
    have hc := least_candidate (ex := ex) G sub hp least (low _ hp) (lt_of_le_of_lt (least _ hb) hbl) hu
      (fun e => miss (e ▸ ha))
    apply miss (ih (children p hc) (Finset.insert_subset ha sub) ?_)
    intro c hc'
    obtain ⟨ca,cn⟩ := Finset.mem_sdiff.mp hc'
    have cb : c ∉ B := fun h => cn (Finset.mem_insert_of_mem h)
    exact lt_of_le_of_ne (least _ (Finset.mem_sdiff.mpr ⟨ca,cb⟩))
      (fun e => cn (e ▸ Finset.mem_insert_self p B))

def base : Finset ℕ := {3,5,7,19,31,607}


def part (n p : ℕ) : ℚ := 1 + 1 / (p : ℚ) ^ n.factorization p

lemma whole {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, part n p = 2 := by
  have hu := congrArg (Nat.cast : ℕ → ℚ) (prod_eq_two_mul hn)
  have hv := congrArg (Nat.cast : ℕ → ℚ) (prod_primeFactors_pow_self hn.2.ne')
  push_cast at hu hv
  have e : ∏ p ∈ n.primeFactors, part n p =
      (∏ p ∈ n.primeFactors, (1 + (p : ℚ)^n.factorization p)) /
      (∏ p ∈ n.primeFactors, (p : ℚ)^n.factorization p) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpos : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    unfold part
    field_simp
    ring
  rw [e,hu,hv]
  have hpos : (0 : ℚ) < n := by exact_mod_cast hn.2
  field_simp

abbrev Q : ℕ := 59649589127497217
def ceilingFactor (R : ℕ) : ℚ :=
  (1 + 1/(2 : ℚ)^128) * (1 + 1/(Q : ℚ)^2) * (1 + 1/(R : ℚ)^2)

lemma balance {n R : ℕ} {A S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (mem : ∀ p, p ∈ A ↔ p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∉ S)
    (hSR : S = {Q,R}) (neq : Q ≠ R) (ha : 128 ≤ padicValNat 2 n) :
    ∃ t : ℚ, 1 ≤ t ∧ t ≤ ceilingFactor R ∧ t * weight A = 2 := by
  have sd : ∀ p ∈ S, p ∣ n := fun p hp =>
    (dvd_pow_self p (by decide : 2 ≠ 0)).trans ((hS p).mp hp).2.2
  have he : n.primeFactors = insert 2 (S ∪ A) := by
    ext p
    simp only [Finset.mem_insert,Finset.mem_union,Nat.mem_primeFactors]
    constructor
    · rintro ⟨pp,pd,_⟩
      by_cases e : p = 2
      · exact Or.inl e
      by_cases hs : p ∈ S
      · exact Or.inr (Or.inl hs)
      exact Or.inr (Or.inr ((mem p).mpr ⟨pp,e,pd,hs⟩))
    · rintro (rfl | hs | hp)
      · exact ⟨Nat.prime_two,dvd_of_one_le_padicValNat (by omega),hn.2.ne'⟩
      · exact ⟨((hS p).mp hs).1,sd _ hs,hn.2.ne'⟩
      · exact ⟨((mem p).mp hp).1,((mem p).mp hp).2.2.1,hn.2.ne'⟩
  have d : Disjoint S A := Finset.disjoint_left.mpr fun p hs hp => ((mem p).mp hp).2.2.2 hs
  have n2 : 2 ∉ S ∪ A := by
    intro h
    rcases Finset.mem_union.mp h with hs|hp
    · exact ((hS _).mp hs).2.1 rfl
    · exact ((mem _).mp hp).2.1 rfl
  have ew : ∏ p ∈ A, part n p = weight A := by
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨pp,h2,pd,ps⟩ := (mem p).mp hp
    have hpos := pp.factorization_pos_of_dvd hn.2.ne' pd
    have hlt : ¬ 2 ≤ n.factorization p := fun h =>
      ps ((hS p).mpr ⟨pp,h2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    simp [part,w,show n.factorization p = 1 by omega]
  have eqn := whole hn
  rw [he, Finset.prod_insert n2, Finset.prod_union d,ew,hSR, Finset.prod_pair neq] at eqn
  have factor_le : ∀ p ∈ S, part n p ≤ 1 + 1/(p : ℚ)^2 := by
    intro p hp
    obtain ⟨pp,_,ps⟩ := (hS p).mp hp
    have hge := (pp.pow_dvd_iff_le_factorization hn.2.ne').mp ps
    have h1 : (1 : ℚ) ≤ p := by exact_mod_cast pp.one_lt.le
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 hge)
  have b2 : part n 2 ≤ 1 + 1/(2 : ℚ)^128 := by
    unfold part
    rw [Nat.factorization_def _ Nat.prime_two]
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)) _
  have hQ := factor_le Q (hSR ▸ Finset.mem_insert_self Q {R})
  have hR := factor_le R (hSR ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self R))
  have hge (p : ℕ) : 1 ≤ part n p := by unfold part; linarith [show (0:ℚ) ≤ 1/(p : ℚ)^n.factorization p by positivity]
  refine ⟨part n 2 * part n Q * part n R,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (hge _) (hge _)) (hge _),?_,by linarith only [eqn]⟩
  exact mul_le_mul (mul_le_mul b2 hQ (zero_le_one.trans (hge _)) (by positivity)) hR
    (zero_le_one.trans (hge _)) (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma first_check : audit 5 base 151 223 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma second_check : audit 5 (insert 223 base) 151 3967 = true := by decide +kernel

def full : Finset ℕ := insert 3967 (insert 223 base)

lemma full_weight : weight full = 2 / (536977087/536870912) := by decide +kernel

lemma cutoff {A S : Finset ℕ} (G : Graph A S) (sub : full ⊆ A) {p : ℕ} (hp : p ∈ A \ full) :
    5057 ≤ p := by
  obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hp
  have h := (weight_mono (Finset.insert_subset ha sub)).trans G.upper
  change (∏ p ∈ insert p full, w p) ≤ 2 at h
  rw [Finset.prod_insert hn, ← (show weight full = ∏ p ∈ full, w p from rfl),full_weight] at h
  have hpos : (0 : ℚ) < p := by exact_mod_cast (G.primes p ha).1.pos
  unfold w at h
  field_simp at h
  by_contra! hl
  have hu : (p : ℚ) ≤ 5056 := by exact_mod_cast (show p ≤ 5056 by omega)
  linarith

lemma solve_graph {R : ℕ} {A S : Finset ℕ} (G : Graph A S) (sr : S = {Q,R})
    (sub : base ⊆ A) (low : ∀ p ∈ A \ base, 151 < p)
    (bt : ∃ t : ℚ, 1 ≤ t ∧ t ≤ ceilingFactor R ∧ t * weight A = 2) :
    ∃ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ 5057 ≤ p ∧ p % 3 = 1 ∧ p ≠ Q ∧ p ≠ R) ∧
    (∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 →
      q ∈ P ∨ q = 223 ∨ q = 3967 ∨ q = 607 ∨ q = Q ∨ q = R) ∧
    (∀ q : ℕ, (q ∈ P ∨ q = 223 ∨ q = 3967 ∨ q = 607) → ∀ p₁ ∈ P, ∀ p₂ ∈ P,
      q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂) ∧
    (∀ q : ℕ, (q ∈ P ∨ q = 223 ∨ q = 3967 ∨ q = 607) → ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1) ∧
    ((536977087/536870912)/ceilingFactor R ≤ ∏ p ∈ P, ((p:ℚ)+1)/p) ∧
    ((∏ p ∈ P, ((p:ℚ)+1)/p) ≤ 536977087/536870912) := by
  classical
  have m223 := audited G first_check sub low
  have sub' := Finset.insert_subset m223 sub
  have m3967 := audited G second_check sub' (fun p hp => low p
    (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp).1,
      fun h => (Finset.mem_sdiff.mp hp).2 (Finset.mem_insert_of_mem h)⟩))
  have fs : full ⊆ A := Finset.insert_subset m3967 sub'
  let P := A \ full
  have pa : ∀ p ∈ P, p ∈ A := fun p hp => (Finset.mem_sdiff.mp hp).1
  have hit : ∀ q ∈ ({3,5,7,19,31} : Finset ℕ), ∃ b ∈ full, q ∣ b+1 := by decide
  have nohit : ∀ p ∈ P, ∀ q ∈ ({3,5,7,19,31} : Finset ℕ), ¬ q ∣ p+1 := by
    intro p hp q hq hd
    obtain ⟨b,hb,hd'⟩ := hit q hq
    have qs : ({3,5,7,19,31} : Finset ℕ) ⊆ full := by decide
    exact (Finset.mem_sdiff.mp hp).2 (G.unique _ (fs (qs hq)) _ (pa _ hp) _ (fs hb) hd hd' ▸ hb)
  have inA : ∀ q, (q ∈ P ∨ q = 223 ∨ q = 3967 ∨ q = 607) → q ∈ A := by
    rintro q (hq|rfl|rfl|rfl)
    · exact pa _ hq
    · exact m223
    · exact m3967
    · exact sub (by decide)
  refine ⟨P,?_,?_,?_,?_,?_⟩
  · intro p hp
    have pp := (G.primes _ (pa _ hp)).1
    have size := cutoff G fs hp
    have ps := G.disj _ (pa _ hp)
    rw [sr,Finset.mem_insert,Finset.mem_singleton] at ps
    have h0 : ¬ 3 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp h
      omega
    have h2 := nohit p hp 3 (by decide)
    exact ⟨pp,size,by omega,fun h => ps (Or.inl h),fun h => ps (Or.inr h)⟩
  · intro p hp q hq hq2 hd
    rcases G.closed _ (pa _ hp) _ hq hq2 hd with hs|ha
    · rw [sr,Finset.mem_insert,Finset.mem_singleton] at hs
      exact Or.inr (Or.inr (Or.inr (Or.inr hs)))
    by_cases hf : q ∈ full
    · have split : ∀ q ∈ full, q ∈ ({3,5,7,19,31} : Finset ℕ) ∨ q = 223 ∨ q = 3967 ∨ q = 607 := by decide
      rcases split _ hf with h|h|h|h
      · exact False.elim (nohit _ hp _ h hd)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨ha,hf⟩)
  · intro q hq p hp b hb
    exact G.unique _ (inA q hq) _ (pa p hp) _ (pa b hb)
  · intro q hq p hp
    simpa [pow_two] using G.simple _ (inA q hq) _ (pa p hp)
  · have ep : (∏ p ∈ P, ((p:ℚ)+1)/p) = weight P := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpos : (0:ℚ) < p := by exact_mod_cast (G.primes _ (pa _ hp)).1.pos
      unfold w
      field_simp
    rw [ep]
    obtain ⟨t,ht,hc,eqn⟩ := bt
    have mul : weight P * weight full = weight A := Finset.prod_sdiff fs
    rw [← mul,full_weight] at eqn
    have norm : t * weight P = 536977087/536870912 := by linarith only [eqn]
    have w0 := zero_le_one.trans (weight_one P)
    constructor
    · apply (div_le_iff₀ (by linarith : 0 < ceilingFactor R)).mpr
      rw [← norm,mul_comm]
      exact mul_le_mul_of_nonneg_left hc w0
    · rw [← norm]
      simpa using mul_le_mul_of_nonneg_right ht w0

end HThreeTransfer

open HThreeTransfer
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1.H3 := by
  classical
  intro n hn S hS hadm hprod ha _ h3 h5 h7 h19 h31 h607 hsmall hc hQ hR
  obtain ⟨R,choice,pr,rsq⟩ : ∃ R : ℕ, (R = 5704689200685129054721 ∨ R = 407477800048937789623) ∧
      R.Prime ∧ R^2 ∣ n := by
    rcases hR with h|h
    · exact ⟨_,Or.inl rfl,prime_5704689200685129054721,Nat.pow_dvd_of_le_of_pow_dvd (by decide) h⟩
    · exact ⟨_,Or.inr rfl,prime_407477800048937789623,Nat.pow_dvd_of_le_of_pow_dvd (by decide) h⟩
  have bigR : 1000000 ≤ R := by rcases choice with rfl|rfl <;> decide
  have neq : Q ≠ R := by rcases choice with rfl|rfl <;> decide
  have mq : Q ∈ S := (hS Q).mpr ⟨prime_59649589127497217,by decide,
    Nat.pow_dvd_of_le_of_pow_dvd (by decide : 2 ≤ 16) hQ⟩
  have mr : R ∈ S := (hS R).mpr ⟨pr,ne_of_gt (lt_of_lt_of_le (by decide : 2 < 1000000) bigR),rsq⟩
  have sr : S = {Q,R} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro mq mr
    · rw [hc,Finset.card_pair neq]
  have hl : ∀ p ∈ S, 1000000 ≤ p := by
    intro p hp
    rw [sr,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · decide
    · exact bigR
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide : 1 ≤ 128) ha)
  obtain ⟨_,_,K,K',A,primeA,kS,_,E,mem⟩ := core_setup hn hS hadm hprod h2
  obtain ⟨closure,_,unique,_,_,simple,_,_⟩ := facts primeA kS E
  have bt := balance hn hS mem sr neq ha
  obtain ⟨t,ht,hceil,te⟩ := bt
  have G : HThreeTransfer.Graph A S := by
    refine ⟨primeA,hl,fun p hp => ((mem p).mp hp).2.2.2,?_,?_,?_,?_,?_,?_,?_⟩
    · intro p hp q hq h2q hd
      by_cases qs : q ∈ S
      · exact Or.inl qs
      exact Or.inr (closure _ hq h2q qs _ hp hd)
    · intro q hq
      obtain ⟨qp,q2,_,qs⟩ := (mem q).mp hq
      exact unique q qp q2 qs
    · intro q hq
      obtain ⟨qp,q2,_,qs⟩ := (mem q).mp hq
      exact simple q qp q2 qs
    · rw [hc,sr,Finset.prod_pair neq]
      rcases choice with rfl|rfl <;> norm_num [Q]
    · exact fun p hp => ⟨((hS p).mp hp).1,(hadm p hp).2⟩
    · have bound : ceilingFactor R ≤ 2000000000/1999999999 := by
        rcases choice with rfl|rfl <;> norm_num [ceilingFactor,Q]
      have hu := mul_le_mul_of_nonneg_right (hceil.trans bound) (zero_le_one.trans (weight_one A))
      linarith only [te,hu]
    · have := mul_le_mul_of_nonneg_right ht (zero_le_one.trans (weight_one A))
      linarith only [this,te]
  have sub : base ⊆ A := by
    intro p hp
    have prBase : ∀ q ∈ base, q.Prime ∧ q ≠ 2 ∧ q < 1000000 := by
      intro q hq
      simp only [base,Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    obtain ⟨pp,p2,psz⟩ := prBase _ hp
    refine (mem p).mpr ⟨pp,p2,?_,fun hs => (hl p hs).not_gt psz⟩
    simp only [base,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have low : ∀ p ∈ A \ base, 151 < p := by
    intro p hp
    obtain ⟨pa,pb⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨pp,p2,pn,_⟩ := (mem p).mp pa
    by_contra! h
    rcases hsmall p pp pn (Nat.lt_succ_of_le h) with e|rfl|rfl|rfl|rfl|rfl
    · exact p2 e
    all_goals exact pb (by decide)
  exact ⟨R,choice,solve_graph G sr sub low ⟨t,ht,hceil,te⟩⟩
