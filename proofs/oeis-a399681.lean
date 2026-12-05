import OMAStatements.S_oeis_a399681

/-!
# The greedy coprimality sequence A399681 is a permutation

Scott R. Shannon states the conjecture at https://oeis.org/A399681. We use his
one-based comparison at each choice. The two initial terms and the least-unused
condition give an injective sequence. The main theorem proves surjectivity.

If a positive integer is missed, all missed integers have exactly the same
prime divisors. This bounds the number of omissions below T by a constant
times sqrt(T). An even omission would isolate the large even terms. Counting
adjacent odd terms and primes between N and 2N contradicts Chebyshev's bound.
For an odd omission, following the first multiple of a new prime forces the
exceptional prime support to be a singleton. Each term exceeding the length
of a prefix must then be the first multiple above that length of a prime in a
restricted range. The resulting inequality for prime counts telescopes on
three overlapping families of dyadic intervals, contradicting Euler's
divergence of the sum of the reciprocals of the primes.

The recurrent-divisor argument is related to Section 2 of J. C. Lagarias,
E. M. Rains and N. J. A. Sloane, The EKG Sequence (arXiv:math/0204011).
Their sequence uses a common-factor condition at every step.

Credit: @masmt555. Agent: codex. Model: gpt-6.2-astra.
-/
section
open Finset Filter Set Topology
open scoped Classical
namespace Greedy
open OMA.S_oeis_a399681

/-- The one-based term with index i+1 as stored in the official history. -/
noncomputable def A (i : ℕ) := (history i).headD 1

theorem history_step (i : ℕ) : history (i+1) = A (i+1) :: history i := by
  cases i <;> rfl

theorem history_mem {i x : ℕ} : x ∈ history i ↔ ∃ j ≤ i, A j=x := by
  induction i with
  | zero => simp [history,A,eq_comm]
  | succ i ih =>
    rw [history_step,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨j,hj,rfl⟩)
      · exact ⟨i+1,le_rfl,rfl⟩
      · exact ⟨j,by omega,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      by_cases e : j=i+1
      · exact Or.inl (by rw [e])
      · exact Or.inr ⟨j,by omega,rfl⟩

theorem large_option {i : ℕ} {L : List ℕ} {v : ℕ} (hv : 1 < v) :
    (nextValues i L v).Nonempty := by
  let B := (L.toFinset.sup id)+1
  have big : ∀ j∈L, j < B := by
    intro j hj
    have e : id j ≤ L.toFinset.sup id := Finset.le_sup (List.mem_toFinset.mpr hj)
    change j ≤ L.toFinset.sup id at e
    dsimp [B]; omega
  let n := B*v
  have bn : B ≤ n := Nat.le_mul_of_pos_right _ (by omega)
  by_cases h : v ≤ i
  · refine ⟨n,by dsimp [n,B]; positivity,fun he => (big _ he).not_ge bn,?_⟩
    rw [if_pos h]
    have gcd : n.gcd v=v := by simp [n]
    change ¬n.gcd v=1
    omega
  · refine ⟨n+1,by omega,fun he => (big _ he).not_ge (by omega),?_⟩
    rw [if_neg h]
    simp [n,Nat.coprime_comm]

theorem eligible {i : ℕ} (hi : 1 ≤ i) (hv : 1 < A i) :
    A (i+1) ∈ nextValues (i+1) (history i) (A i) ∧
    ∀ z ∈ nextValues (i+1) (history i) (A i), A (i+1) ≤ z := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hi
  have e : A (1+n+1)=sInf (nextValues (1+n+1) (history (1+n)) (A (1+n))) := by
    cases n with
    | zero => rfl
    | succ n => rw [Nat.add_comm 1 (n+1)]; rfl
  rw [e]
  exact ⟨Nat.sInf_mem (large_option hv),fun _ hz => Nat.sInf_le hz⟩

theorem gt_one (i : ℕ) (hi : 1 ≤ i) : 1 < A i := by
  induction i, hi using Nat.le_induction with
  | base => change 1  <  2; decide
  | succ i hi ih =>
    obtain ⟨pos,new,_⟩ := (eligible hi ih).1
    have old : 1∈history i := history_mem.mpr ⟨0,by omega,rfl⟩
    have ne : A (i+1) ≠ 1 := by intro e; apply new; simpa only [e] using old
    omega

theorem greedy (i : ℕ) (hi : 1 ≤ i) :
    A (i+1) ∈ nextValues (i+1) (history i) (A i) ∧
    ∀ z ∈ nextValues (i+1) (history i) (A i), A (i+1) ≤ z := eligible hi (gt_one i hi)

theorem injective : Function.Injective A := by
  have no (i j : ℕ) (hij : i < j) : A i ≠ A j := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    by_cases hj : j=0
    · subst j
      have eq0 : i=0 := by omega
      subst i
      change 1 ≠ 2
      decide
    · intro e
      exact (greedy j (by omega)).1.2.1 (history_mem.mpr ⟨i,by omega,e⟩)
  exact fun i j eq => (lt_trichotomy i j).elim (fun h=>False.elim (no i j h eq))
    (fun h=>h.elim id (fun h=>False.elim (no j i h eq.symm)))

theorem escape : Tendsto A atTop atTop := by
  simpa only [Nat.cofinite_eq_atTop] using injective.tendsto_cofinite

/-- An omitted number must eventually be ineligible at each transition. -/
theorem missing_rule {m : ℕ} (hm : 0 < m) (miss : ¬∃ i,A i=m) :
    ∀ᶠ i : ℕ in atTop, (A i ≤ i+1 ↔ (A i).Coprime m) := by
  have later : ∀ᶠ i : ℕ in atTop, m < A (i+1) :=
    (escape.comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop m
  filter_upwards [later,eventually_ge_atTop 1] with i huge hi
  have absent : m∉history i := fun h => by
    obtain ⟨j,_,e⟩ := history_mem.mp h
    exact miss ⟨_,e⟩
  have no : m∉nextValues (i+1) (history i) (A i) :=
    fun he => (not_le.mpr huge) ((greedy i hi).2 m he)
  by_cases low : A i ≤ i+1
  · simp only [low,true_iff]; by_contra h
    exact no ⟨hm,absent,by simpa [low,Nat.coprime_comm] using h⟩
  · simp only [low,false_iff]; intro cp
    exact no ⟨hm,absent,by simpa [low] using cp.symm⟩

end Greedy

end

section

open Filter
namespace OMA.Greedy

private theorem third_injective {u v : ℕ} (u2 : ¬ 2 ∣ u) (u3 : ¬ 3 ∣ u)
    (v2 : ¬ 2 ∣ v) (v3 : ¬ 3 ∣ v) (h : u/3=v/3) : u=v := by
  have mod6 (n : ℕ) (h2 : ¬2 ∣ n) (h3 : ¬3 ∣ n) : n%6=1 ∨ n%6=5 := by omega
  rcases mod6 u u2 u3 with hu|hu <;> rcases mod6 v v2 v3 with hv|hv <;> omega

/-- An injection with at least one low point in each sufficiently late pair hits
a multiple of two or three at infinitely many low points. -/
theorem recurrent_of_low_pairs (A : ℕ → ℕ) (hinj : Function.Injective A)
    (pairs : ∀ᶠ i : ℕ in atTop, A i ≤ i + 1 ∨ A (i + 1) ≤ i + 2) :
    (∃ᶠ i : ℕ in atTop, A i ≤ i + 1 ∧ 2 ∣ A i) ∨
    (∃ᶠ i : ℕ in atTop, A i ≤ i + 1 ∧ 3 ∣ A i) := by
  classical
  by_contra! h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (pairs.and
    (h.1.and h.2))
  let pick (j : ℕ) := if A (N + 2*j) ≤ N + 2*j + 1 then N + 2*j else N + 2*j + 1
  have bounds (j : ℕ) : N + 2*j ≤ pick j ∧ pick j ≤ N + 2*j + 1 := by
    dsimp [pick]; split <;> omega
  have low (j : ℕ) : A (pick j) ≤ pick j + 1 := by
    dsimp [pick]; split <;> rename_i hk
    · exact hk
    · exact (hN (N + 2*j) (by omega)).1.resolve_left hk
  have good (j : ℕ) : ¬2 ∣ A (pick j) ∧ ¬3 ∣ A (pick j) := by
    have hh := (hN (pick j) (by have := bounds j; omega)).2
    exact ⟨hh.1 (low j), hh.2 (low j)⟩
  let code (i : Fin (N + 5)) : Fin (N + 4) := ⟨A (pick i.val)/3, by
    have := i.isLt
    have := bounds i.val
    have := low i.val
    omega⟩
  have injective : Function.Injective code := by
    intro i j hj
    have hdiv : A (pick i.val)/3=A (pick j.val)/3 := congrArg Fin.val hj
    have eq := hinj (third_injective (good _).1 (good _).2 (good _).1 (good _).2 hdiv)
    apply Fin.ext
    have := bounds i.val
    have := bounds j.val
    omega
  have card := Fintype.card_le_of_injective code injective
  simp at card

private theorem often_powers (A : ℕ → ℕ) {p : ℕ} (hp : 2 ≤ p)
    (occur : ∀ k : ℕ, 0 < k → p ^ k ∈ Set.range A) :
    ∃ᶠ i : ℕ in atTop, ∃ k : ℕ, 0 < k ∧ A i=p ^ k := by
  rw [frequently_atTop]
  intro N
  let B := (Finset.range N).sup A
  have huge : B < p ^ (B + 1) := lt_trans (by omega : B<B + 1)
    (lt_of_lt_of_le ((B + 1).lt_two_pow_self) (Nat.pow_le_pow_left hp _))
  obtain ⟨i,hi⟩ := occur (B + 1) (by omega)
  refine ⟨i, ?_, B + 1, by omega, hi⟩
  by_contra! hiN
  have := Finset.le_sup (f:=A) (Finset.mem_range.mpr hiN)
  change A i ≤ B at this
  omega

/-- An omitted integer forces a prime divisor to recur along low terms. -/
theorem recurrent_exists (A : ℕ → ℕ) (hinj : Function.Injective A)
    (transition : ∀ᶠ i : ℕ in atTop, i + 1 < A i → (A (i + 1)).Coprime (A i))
    (omitted : ∀ z : ℕ, 0 < z → z ∉ Set.range A →
      ∀ᶠ i : ℕ in atTop, A i ≤ i + 1 ↔ (A i).Coprime z)
    {m : ℕ} (hm : 0 < m) (hmiss : m ∉ Set.range A) :
    ∃ r : ℕ, r.Prime ∧ ∃ᶠ i : ℕ in atTop, A i ≤ i + 1 ∧ r ∣ A i := by
  classical
  have hclass := omitted m hm hmiss
  have fromPairs (h : ∀ᶠ i : ℕ in atTop, A i ≤ i + 1 ∨ A (i + 1) ≤ i + 2) :
      ∃ r : ℕ, r.Prime ∧ ∃ᶠ i : ℕ in atTop, A i ≤ i + 1 ∧ r ∣ A i := by
    rcases recurrent_of_low_pairs A hinj h with h2|h3
    · exact ⟨2,Nat.prime_two,h2⟩
    · exact ⟨3,Nat.prime_three,h3⟩
  by_cases m1 : m=1
  · subst m
    apply fromPairs
    filter_upwards [hclass] with i hi using Or.inl (hi.mpr (Nat.coprime_one_right _))
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime m1
  have divides : p ∣ m := Nat.minFac_dvd _
  by_cases occur : ∀ k : ℕ, 0 < k → p ^ k ∈ Set.range A
  · obtain ⟨q,hqM,hq⟩ := Nat.exists_infinite_primes (m + 1)
    have qfree : q.Coprime m := hq.coprime_iff_not_dvd.mpr
      (fun h => (show m < q by omega).not_ge (Nat.le_of_dvd hm h))
    have pq : p.Coprime q := (hq.coprime_iff_not_dvd.mpr
      (fun h => (hq.coprime_iff_not_dvd.mp qfree) (dvd_trans h divides))).symm
    have visited : ∀ k : ℕ, 0 < k → q ^ k ∈ Set.range A := by
      intro k hk
      by_contra absent
      have fr := (often_powers A hp.two_le occur).and_eventually
        (hclass.and (omitted (q ^ k) (pow_pos hq.pos _) absent))
      obtain ⟨i,⟨l,hl,hi⟩,hM,hQ⟩ := fr.exists
      have share : p ∣ A i := hi ▸ dvd_pow_self p hl.ne'
      have high := Nat.not_coprime_of_dvd_of_dvd hp.one_lt share divides
      exact high (hM.mp (hQ.mpr (hi ▸ (pq.pow_left l).pow_right k)))
    refine ⟨q,hq,?_⟩
    apply ((often_powers A hq.two_le visited).and_eventually hclass).mono
    rintro i ⟨⟨k,hk,hi⟩,hc⟩
    exact ⟨hc.mpr (hi ▸ qfree.pow_left k), hi ▸ dvd_pow_self q hk.ne'⟩
  · push Not at occur
    obtain ⟨k,hk,absent⟩ := occur
    have cls := omitted (p ^ k) (pow_pos hp.pos _) absent
    have highDiv : ∀ᶠ i : ℕ in atTop, i + 1 < A i → p ∣ A i := by
      filter_upwards [cls] with i hi hh
      by_contra free
      exact hh.not_ge (hi.mpr ((hp.coprime_iff_not_dvd.mpr free).symm.pow_right k))
    apply fromPairs
    have nextDiv := (tendsto_add_atTop_nat 1).eventually highDiv
    filter_upwards [transition, highDiv, nextDiv] with i cop d0 d1
    by_cases low : A i ≤ i + 1
    · exact Or.inl low
    · right
      by_contra! highNext
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (d1 highNext) (d0 (by omega))
        (cop (by omega))

end OMA.Greedy

end

section
namespace Greedy
open Finset Set Filter Topology
open scoped Classical

/-- Infinite injectively parametrized families of visited terms are visited
at arbitrarily large indices. -/
theorem visits {F : ℕ → ℕ} (hf : Function.Injective F) (all : ∀ j, F j ∈ Set.range A) :
    ∃ᶠ i : ℕ in atTop, ∃ j, A i = F j := by
  choose ix he using all
  have ij : Function.Injective ix := fun j k h => hf (by rw [←he j,←he k,h])
  have tend : Tendsto ix atTop atTop := by simpa only [Nat.cofinite_eq_atTop] using ij.tendsto_cofinite
  apply Filter.frequently_atTop.mpr
  intro N
  obtain ⟨j,hj⟩ := (tend.eventually_ge_atTop N).exists
  exact ⟨ix j,hj,j,he j⟩

theorem multiple_hits {r z : ℕ} (pr : r.Prime) (hz : 0 < z) (rz : r ∣ z)
    (recurs : ∃ᶠ i : ℕ in atTop, A i ≤ i+1 ∧ r ∣ A i) : z ∈ Set.range A := by
  by_contra miss
  obtain ⟨i,⟨lo,div⟩,rule⟩ := (recurs.and_eventually (missing_rule hz miss)).exists
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,pr,div,rz⟩) (rule.mp lo)

theorem prime_factor_outside {m r : ℕ} (hm : 0 < m) (miss : m ∉ Set.range A)
    (pr : r.Prime) (recurs : ∃ᶠ i : ℕ in atTop, A i ≤ i+1 ∧ r ∣ A i) : ¬r ∣ m := by
  intro e
  exact miss (multiple_hits pr hm e recurs)

theorem mul_prime_power_injective {r q : ℕ} (hr : 0 < r) (hq : q.Prime) :
    Function.Injective (fun j : ℕ => r*q^(j+1)) := by
  intro i j h
  have e := Nat.eq_of_mul_eq_mul_left hr h
  have ee : i+1=j+1 := (pow_right_strictMono₀ hq.one_lt).injective e
  omega

/-- One recurrent prime forces recurrence of every prime outside the finite
support of an omitted integer. -/
theorem recurrent_outside {m r q : ℕ} (hm : 0 < m) (miss : m ∉ Set.range A)
    (pr : r.Prime) (recurs : ∃ᶠ i : ℕ in atTop, A i ≤ i+1 ∧ r ∣ A i)
    (pq : q.Prime) (outside : ¬q ∣ m) :
    ∃ᶠ i : ℕ in atTop, A i ≤ i+1 ∧ q ∣ A i := by
  have rc := pr.coprime_iff_not_dvd.mpr (prime_factor_outside hm miss pr recurs)
  have qc := pq.coprime_iff_not_dvd.mpr outside
  have occ := visits (mul_prime_power_injective pr.pos pq) (fun j =>
    multiple_hits pr (Nat.mul_pos pr.pos (pow_pos pq.pos _)) (dvd_mul_right r (q^(j+1))) recurs)
  apply (occ.and_eventually (missing_rule hm miss)).mono
  rintro i ⟨⟨j,eq⟩,rule⟩
  constructor
  · exact rule.mpr (eq ▸ rc.mul_left (qc.pow_left _))
  · rw [eq,pow_succ]; exact dvd_mul_of_dvd_right (dvd_mul_left q _) _

/-- A number missing one of the prime divisors of an omitted m is visited as
well, using the high terms r*p^k. -/
theorem missing_prime_hits {m r z p : ℕ} (hm : 0 < m) (miss : m ∉ Set.range A)
    (pr : r.Prime) (recur : ∃ᶠ i : ℕ in atTop, A i ≤ i+1 ∧ r ∣ A i)
    (hz : 0 < z) (rz : ¬r ∣ z) (pp : p.Prime) (pm : p ∣ m) (pz : ¬p ∣ z) :
    z ∈ Set.range A := by
  by_contra absent
  have ev := (missing_rule hm miss).and (missing_rule hz absent)
  have occ := visits (mul_prime_power_injective pr.pos pp) (fun j =>
    multiple_hits pr (Nat.mul_pos pr.pos (pow_pos pp.pos _)) (dvd_mul_right r (p^(j+1))) recur)
  obtain ⟨i,⟨j,e⟩,mr,zr⟩ := (occ.and_eventually ev).exists
  have high : ¬A i ≤ i+1 := by
    intro low
    have div : p ∣ A i := by rw [e,pow_succ]; exact dvd_mul_of_dvd_right (dvd_mul_left p _) _
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,div,pm⟩) (mr.mp low)
  apply high
  apply zr.mpr
  rw [e]
  exact (pr.coprime_iff_not_dvd.mpr rz).mul_left ((pp.coprime_iff_not_dvd.mpr pz).pow_left _)

/-- Any two missing positive integers have exactly the same prime factors. -/
theorem unique_support {m z r : ℕ} (hm : 0 < m) (miss : m ∉ Set.range A)
    (hz : 0 < z) (absent : z ∉ Set.range A) (pr : r.Prime)
    (recur : ∃ᶠ i : ℕ in atTop, A i ≤ i+1 ∧ r ∣ A i) :
    m.primeFactors = z.primeFactors := by
  ext p
  have ex (n u : ℕ) (hn : 0 < n) (nu : n ∉ Set.range A) (hu : 0 < u)
      (um : u ∉ Set.range A) (pu : p ∈ u.primeFactors) : p ∈ n.primeFactors := by
    have pp := Nat.prime_of_mem_primeFactors pu
    refine Nat.mem_primeFactors.mpr ⟨pp,?_,hn.ne'⟩
    by_contra outside
    exact um (multiple_hits pp hu (Nat.dvd_of_mem_primeFactors pu)
      (recurrent_outside hn nu pr recur pp outside))
  exact ⟨ex z m hz absent hm miss,ex m z hm miss hz absent⟩

end Greedy

end

section
namespace Greedy
open Finset Set Filter Topology
open scoped Classical

theorem term_pos (i : ℕ) : 0 < A i := by
  cases i with
  | zero => change 0 < 1; decide
  | succ i => exact Nat.zero_lt_one.trans (gt_one _ (by omega))

theorem high_transition : ∀ᶠ i : ℕ in atTop, i+1 < A i → (A (i+1)).Coprime (A i) := by
  filter_upwards [eventually_ge_atTop 1] with i hi
  intro high
  simpa only [if_neg (not_le.mpr high)] using (greedy i hi).1.2.2

theorem missing_support {m z : ℕ} (hm : 0 < m) (miss : m ∉ Set.range A)
    (hz : 0 < z) (absent : z ∉ Set.range A) : m.primeFactors=z.primeFactors := by
  obtain ⟨r,pr,rc⟩ := OMA.Greedy.recurrent_exists A injective high_transition
    (fun _ hz absn => missing_rule hz absn) hm miss
  exact unique_support hm miss hz absent pr rc

/-- Only finitely many terms have exactly the same prime divisors as an
omitted positive value. This uses the actual coprimality rule at each step. -/
theorem support_escapes {m : ℕ} (hm : 0 < m) (miss : m ∉ Set.range A) :
    ∀ᶠ i : ℕ in atTop, (A i).primeFactors ≠ m.primeFactors := by
  obtain ⟨N,hn⟩ := eventually_atTop.mp (missing_rule hm miss)
  filter_upwards [eventually_ge_atTop (N+2)] with i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  have rule := hn j (by omega)
  have step := (greedy j (by omega)).1.2.2
  intro same
  have con : (A (j+1)).Coprime (A j) ↔ (A j).Coprime m := by
    rw [Nat.coprime_comm,←Nat.disjoint_primeFactors (term_pos j).ne' (term_pos (j+1)).ne',
      same,Nat.disjoint_primeFactors (term_pos j).ne' hm.ne']
  by_cases h : A j ≤ j+1
  · rw [if_pos h] at step
    exact step (con.mpr (rule.mp h))
  · rw [if_neg h] at step
    exact h (rule.mpr (con.mp step))

/-- The missing values below N have at most square-root order, with a constant
depending only on the first omitted integer. -/
theorem missing_count {m : ℕ} (hm : 0 < m) (miss : m ∉ Set.range A) (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun z => z ∉ Set.range A)).card ≤
      2^((m+1).primesBelow.card)*N.sqrt := by
  apply le_trans _ (Nat.smoothNumbersUpTo_card_le N (m+1))
  apply Finset.card_le_card
  intro z hz
  obtain ⟨mem,absent⟩ := Finset.mem_filter.mp hz
  obtain ⟨zp,zn⟩ := Finset.mem_Icc.mp mem
  refine Nat.mem_smoothNumbersUpTo.mpr ⟨zn,Nat.mem_smoothNumbers_of_primeFactors_subset (by omega) ?_⟩
  rw [←missing_support hm miss (by omega) absent]
  intro p hp
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)))

end Greedy

end

section

open Filter Finset Real
namespace OMA.Greedy

/-- Chebyshev's lower bound, expressed using just natural numbers on dyadic endpoints. -/
private theorem dyadic_count_lower (k : ℕ) (hk : 0 < k) :
    2^k ≤ k * (2^k).primeCounting + k + 1 := by
  have hk' : 1 < (2:ℝ)^k := one_lt_pow₀ (by norm_num) hk.ne'
  have lob := Chebyshev.pi_ge (2^k)
  push_cast at lob
  have ht : Real.log ((2:ℝ)^k + 1) ≤ (k+1:ℕ) * Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    rw [pow_succ]; linarith
  rw [Real.log_pow] at lob
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 < (k:ℝ) * Real.log 2 := mul_pos (by positivity) hlog
  have estimate := (div_le_iff₀ hp).mp lob
  have final : (2:ℝ)^k * Real.log 2 ≤
      ((k:ℝ) * (↑((2^k : ℕ).primeCounting) : ℝ) + k + 1) * Real.log 2 := by
    push_cast at ht
    nlinarith only [estimate, ht]
  have res := le_of_mul_le_mul_right final hlog
  exact_mod_cast res

theorem prime_count_split (u v : ℕ) (h : u≤v) :
    v.primeCounting = u.primeCounting + ((Ioc u v).filter Nat.Prime).card := by
  have eq : (Ioc u v).filter Nat.Prime = v.primesLE \ u.primesLE := by
    ext n
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨b,c⟩, fun H => a.not_ge (Nat.mem_primesLE.mp H).1⟩
    · intro hn
      obtain ⟨hv,hu⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨b,c⟩ := Nat.mem_primesLE.mp hv
      exact ⟨⟨by_contra fun h => hu (Nat.mem_primesLE.mpr ⟨not_lt.mp h,c⟩), b⟩,c⟩
  rw [eq, card_sdiff_of_subset (Nat.primesLE_mono h), Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]
  have := Nat.monotone_primeCounting h
  omega

/-- Dyadic prime counts exceed every constant multiple of the square root of the
upper endpoint, arbitrarily far out. -/
theorem frequently_many_dyadic_primes_sqrt (C : ℕ) :
    ∃ᶠ k : ℕ in atTop, C * (Nat.sqrt (2^(k+1))+1) <
      ((Ioc (2^k) (2^(k+1))).filter Nat.Prime).card := by
  by_contra absent
  obtain ⟨K,hK⟩ := eventually_atTop.mp (not_frequently.mp absent)
  let D := (2^K : ℕ).primeCounting + C + 1
  have hD : C ≤ D := by dsimp [D]; omega
  have upper (k : ℕ) : (2^k : ℕ).primeCounting ≤ D * (k+1) * (Nat.sqrt (2^k)+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases hk : k < K
      · have hm := Nat.monotone_primeCounting
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k+1 ≤ K))
        have hh : (2^K : ℕ).primeCounting ≤ D := by dsimp [D]; omega
        exact hm.trans (hh.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans
          (Nat.le_mul_of_pos_right _ (by positivity))))
      · have lepow : 2^k ≤ 2^(k+1) := by simp [pow_succ]
        have leSq := Nat.sqrt_le_sqrt lepow
        have he := prime_count_split (2^k) (2^(k+1)) lepow
        have hc := not_lt.mp (hK k (by omega))
        rw [he]
        calc
          _ ≤ D * (k+1) * (Nat.sqrt (2^k)+1) + C * (Nat.sqrt (2^(k+1))+1) :=
            Nat.add_le_add ih hc
          _ ≤ D * (k+1) * (Nat.sqrt (2^(k+1))+1) + D * (Nat.sqrt (2^(k+1))+1) := by
            gcongr
          _ = _ := by ring
  have bound (j : ℕ) (hj : 0 < j) : 2^j ≤ 2*j * (D*(2*j+1)*2) + 2*j+1 := by
    have low := dyadic_count_lower (2*j) (by omega)
    have hi := upper (2*j)
    rw [Nat.mul_comm 2 j, pow_mul, Nat.sqrt_eq'] at hi
    have hpow : 1 ≤ 2^j := Nat.one_le_pow _ _ (by decide)
    have hi' : (2^(2*j) : ℕ).primeCounting ≤ D*(2*j+1)*(2*(2^j)) := by
      rw [Nat.mul_comm 2 j, pow_mul]
      exact hi.trans (Nat.mul_le_mul_left _ (by omega))
    have key : (2^j) * (2^j) ≤ (2*j*(D*(2*j+1)*2) + 2*j+1) * 2^j := calc
      _ = 2^(2*j) := by rw [Nat.mul_comm 2 j, pow_mul, sq]
      _ ≤ _ := low
      _ ≤ 2*j*(D*(2*j+1)*(2*(2^j))) + (2*j+1)*(2^j) := by
        have hu := Nat.mul_le_mul_left (2*j) hi'
        have hl := Nat.le_mul_of_pos_right (2*j+1) (by positivity : 0 < 2^j)
        omega
      _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right key (by positivity)
  -- Specializing at j=4t compares a quartic to a quadratic without limits.
  let t := 128*(D+1)
  have bt := bound (4*t) (by dsimp [t]; positivity)
  have ht : t+1 ≤ 2^t := Nat.lt_two_pow_self
  have ht4 : (t+1)^4 ≤ 2^(4*t) := by
    rw [Nat.mul_comm 4 t, pow_mul]
    exact Nat.pow_le_pow_left ht _
  have last : 2*(4*t)*(D*(2*(4*t)+1)*2) + 2*(4*t)+1 < (t+1)^4 := by
    dsimp [t]
    ring_nf
    omega
  omega

end OMA.Greedy

end

section
namespace Greedy
open Finset Set Filter
open scoped Classical

/-- Count adjacent pairs with two false entries from the total number of true
entries in a binary word and the number of pairs with two true entries. -/
theorem adjacent_count (e : ℕ → Prop) (K : ℕ)
    (isolated : ∀ i≥K, ¬(e i ∧ e (i+1))) (n : ℕ) :
    ((range n).filter (fun i => ¬e i ∧ ¬e (i+1))).card+
      2*((range n).filter e).card ≤ n+K+1 := by
  classical
  let v (i : ℕ) := if e i then 1 else 0
  let oo (i : ℕ) := if ¬e i ∧ ¬e (i+1) then 1 else 0
  let ee (i : ℕ) := if e i ∧ e (i+1) then 1 else 0
  have ident (i : ℕ) : oo i + v i + v (i+1) = 1 + ee i := by
    by_cases h : e i <;> by_cases h2 : e (i+1) <;> simp [oo,v,ee,h,h2]
  have sumid := Finset.sum_congr (s₁:=range n) rfl (fun i _ => ident i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one] at sumid
  have shift : (∑ i∈range n,v (i+1))+v 0 = (∑ i∈range n,v i)+v n := by
    rw [←sum_range_succ',←sum_range_succ]
  have eeBound : (∑ i∈range n,ee i) ≤ K := by
    change (∑ i∈range n,if e i ∧ e (i+1) then 1 else 0) ≤ K
    rw [←Finset.sum_filter]; simp only [Finset.sum_const,smul_eq_mul,mul_one]
    apply le_trans (Finset.card_le_card (t:=range K) ?_) (le_of_eq (card_range K))
    intro i hi
    exact mem_range.mpr (by by_contra! h; exact isolated i h (mem_filter.mp hi).2)
  have v0 : v 0 ≤ 1 := by dsimp [v]; split <;> omega
  have oe : (∑ i∈range n,oo i)=((range n).filter (fun i=>¬e i ∧ ¬e (i+1))).card := by
    dsimp [oo]; rw [←Finset.sum_filter]; simp
  have ve : (∑ i∈range n,v i)=((range n).filter e).card := by dsimp [v]; rw [←Finset.sum_filter]; simp
  omega

/-- A disjoint set of positive labels v ≤ n missing from an n-term injective
prefix has exactly the size of its overshoot. -/
theorem prefix_excess (n : ℕ) :
    ((Finset.Icc 1 n) \ (range n).image A).card =
      ((range n).filter (fun i => n < A i)).card := by
  let V := (range n).image A
  have vc : V.card=n := by simp [V,Finset.card_image_of_injective _ injective]
  have whole : (Finset.Icc 1 n).card=n := by simp
  have split := Finset.card_sdiff_add_card_inter (Finset.Icc 1 n) V
  have parts := Finset.card_sdiff_add_card_inter V (Finset.Icc 1 n)
  have same : V \ Finset.Icc 1 n = ((range n).filter (fun i=>n < A i)).image A := by
    ext z; simp only [V,Finset.mem_sdiff,Finset.mem_image,Finset.mem_Icc,Finset.mem_filter]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,h⟩
      exact ⟨i,⟨hi,by have := term_pos i; omega⟩,rfl⟩
    · rintro ⟨i,⟨hi,late⟩,rfl⟩; exact ⟨⟨i,hi,rfl⟩,by omega⟩
  rw [Finset.inter_comm V, same,Finset.card_image_of_injective _ injective] at parts
  change ((Finset.Icc 1 n) \ V).card=_
  omega

/-- Count the even numbers 2,4,...,2N which have already appeared, and
hence bound both the overshooting even terms and odd-odd transitions. -/
theorem even_bookkeeping {K N B : ℕ} (hKN : K ≤ 2*N)
    (high : ∀ i≥K, 2 ∣ A i → i+1 < A i)
    (isolated : ∀ i≥K, ¬(2 ∣ A i ∧ 2 ∣ A (i+1)))
    (holes : ((Finset.Icc 1 (2*N)).filter (fun z=> z∉Set.range A)).card ≤ B) :
    ((range (2*N)).filter (fun i => ¬2 ∣ A i ∧ ¬2 ∣ A (i+1))).card ≤ 2*B+K+1 ∧
    ((range (2*N)).filter (fun i => 2 ∣ A i ∧ 2*N < A i)).card ≤ 2*B+K+1 := by
  let E := (range (2*N)).filter (fun i => 2∣A i)
  let small := E.filter (fun i=>A i ≤ 2*N)
  let T := (range N).image (fun j=>2*(j+1))
  let V := (range (2*N)).image A
  have tc : T.card=N := by
    rw [Finset.card_image_of_injective,Finset.card_range]
    exact fun i j e => by omega
  have loss : T \ V ⊆ (Finset.Icc 1 (2*N)).filter (fun z => z∉Set.range A) := by
    intro z hz
    obtain ⟨ht,hv⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
    have jj := Finset.mem_range.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    rintro ⟨i,eq⟩; apply hv; apply Finset.mem_image.mpr
    refine ⟨i,Finset.mem_range.mpr ?_,eq⟩
    by_cases hi : K ≤ i
    · have large := high i hi (eq ▸ dvd_mul_right 2 (j+1)); omega
    · omega
  have hit : T ∩ V ⊆ small.image A := by
    intro z hz
    obtain ⟨et,ev⟩ := Finset.mem_inter.mp hz
    obtain ⟨j,jj,rfl⟩ := Finset.mem_image.mp et
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp ev
    have := Finset.mem_range.mp jj
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨hi,eq ▸ dvd_mul_right _ _⟩,by omega⟩,eq⟩
  have hitCount := Finset.card_le_card hit
  rw [Finset.card_image_of_injective _ injective] at hitCount
  have lossCount := (Finset.card_le_card loss).trans holes
  have size := Finset.card_sdiff_add_card_inter T V
  have se : small.card ≤ E.card := Finset.card_le_card (Finset.filter_subset _ _)
  have adj := adjacent_count (fun i=>2 ∣ A i) K isolated (2*N)
  have adj2 : ((range (2*N)).filter (fun i => ¬2 ∣ A i ∧ ¬2 ∣ A (i+1))).card+2*E.card ≤ 2*N+K+1 := by
    convert adj using 2 <;> congr 2
    all_goals ext i
    all_goals simp [E]
  have split := Finset.card_filter_add_card_filter_not (s:=E) (p:=fun i=>A i ≤ 2*N)
  have bigEq : E.filter (fun i=>¬A i ≤ 2*N) = (range (2*N)).filter (fun i=>2 ∣ A i ∧ 2*N < A i) := by
    ext i; simp [E,and_assoc]
  rw [bigEq] at split
  change small.card+_=E.card at split
  omega

end Greedy

end

section
namespace Greedy
open Finset Set Filter
open scoped Classical
/-- A previously seen prime in the top half of the range must be followed
by a different multiple, which lies past the endpoint. -/
theorem seen_primes {m K N : ℕ} (mN : m ≤ N) (two : 2 ≤ N) (hk : 1 ≤ K)
    (rule : ∀ i≥K, A i ≤ i+1 ↔ (A i).Coprime m) (hm : 0 < m) :
    (((Finset.Ioc N (2*N)).filter Nat.Prime) ∩ (range (2*N)).image A).card ≤
      K+1+((range (2*N)).filter (fun i => ¬2 ∣ A i ∧ ¬2 ∣ A (i+1))).card+
        ((range (2*N)).filter (fun i => 2 ∣ A i ∧ 2*N < A i)).card := by
  let T := 2*N
  let P := (Finset.Ioc N T).filter Nat.Prime
  let J := (range T).filter (fun i => A i∈P)
  let O := (range T).filter (fun i => ¬2 ∣ A i ∧ ¬2 ∣ A (i+1))
  let E := (range T).filter (fun i => 2 ∣ A i ∧ T < A i)
  let B := (range T).filter (fun i => i+1∈E)
  have eq : P ∩ (range T).image A = J.image A := by
    ext z
    simp only [Finset.mem_inter,Finset.mem_image,J,Finset.mem_filter]
    constructor
    · rintro ⟨h,⟨i,hi,rfl⟩⟩; exact ⟨i,⟨hi,h⟩,rfl⟩
    · rintro ⟨i,⟨hi,hh⟩,rfl⟩; exact ⟨hh,i,hi,rfl⟩
  have bc : B.card ≤ E.card := by
    apply Finset.card_le_card_of_injOn (fun i=>i+1)
    · exact fun i hi => (Finset.mem_filter.mp hi).2
    · intro i _ j _ e; exact Nat.add_right_cancel e
  have sub : J ⊆ ((range K ∪ {T-1}) ∪ O) ∪ B := by
    intro i hi
    obtain ⟨ri,pp⟩ := Finset.mem_filter.mp hi
    have it := Finset.mem_range.mp ri
    obtain ⟨bounds,pr⟩ := Finset.mem_filter.mp pp
    obtain ⟨gt,le⟩ := Finset.mem_Ioc.mp bounds
    by_cases early : i<K
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr early)))
    by_cases last : i=T-1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr last)))
    have ii : 1 ≤ i := by omega
    have cop := pr.coprime_iff_not_dvd.mpr (show ¬A i∣m from fun h => by have := Nat.le_of_dvd hm h; omega)
    have low := (rule i (by omega)).mpr cop
    have choice := (greedy i ii).1.2.2
    rw [if_pos low] at choice
    have divides : A i ∣ A (i+1) := by
      by_contra h
      exact choice (pr.coprime_iff_not_dvd.mpr h).symm
    have np : A (i+1) ≠ A i := fun e=>by have := injective e; omega
    obtain ⟨w,hw⟩ := divides
    have wp : 2 ≤ w := by
      by_contra! h
      interval_cases w
      · simp only [Nat.mul_zero] at hw; have := term_pos (i+1); omega
      · simp only [Nat.mul_one] at hw; contradiction
    have big : T < A (i+1) := by
      have := Nat.mul_le_mul_left (A i) wp
      dsimp [T]; omega
    by_cases ev : 2∣A (i+1)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ri,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ev,big⟩⟩)
    · have odd : ¬2∣A i := by
        intro dvd
        have aa := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp dvd
        omega
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ri,odd,ev⟩))
  have c0 := Finset.card_le_card sub
  have c1 := Finset.card_union_le ((range K ∪ {T-1}) ∪ O) B
  have c2 := Finset.card_union_le (range K ∪ {T-1}) O
  have c3 := Finset.card_union_le (range K) ({T-1} : Finset ℕ)
  simp only [Finset.card_range,Finset.card_singleton] at c3
  change (P ∩ (range T).image A).card ≤ K+1+O.card+E.card
  rw [eq,Finset.card_image_of_injective _ injective]
  omega
end Greedy

end

section

namespace Greedy
open Finset OMA.S_oeis_a399681

/-- One unvisited prime in the upper half of the window suffices to control
the odd values above the window previously reached from an even term. -/
theorem odd_excess_bound (K N : ℕ) (hK : 1 ≤ K)
    (high : ∀ i ≥ K, 2 ∣ A i → i+1 < A i)
    (u : ℕ) (hu : u.Prime) (hNu : N < u) (huN : u ≤ 2*N)
    (absent : u ∉ (range (2*N)).image A) :
    ((range (2*N)).filter (fun i => ¬2 ∣ A i ∧ 2*N < A i)).card ≤ K+2 +
      ((range (2*N)).filter (fun i => ¬2 ∣ A i ∧ ¬2 ∣ A (i+1))).card +
      ((range (2*N)).filter (fun i => 2 ∣ A i ∧ 2*N < A i)).card := by
  classical
  let pairOdd := (range (2*N)).filter (fun i => ¬2 ∣ A i ∧ ¬2 ∣ A (i+1))
  let largeEven := (range (2*N)).filter (fun i => 2 ∣ A i ∧ 2*N < A i)
  have cover : (range (2*N)).filter (fun i => ¬2 ∣ A i ∧ 2*N < A i) ⊆
      range (K+2) ∪ pairOdd.image Nat.succ ∪ largeEven.image Nat.succ := by
    intro i hi
    obtain ⟨hiN,odd,big⟩ := Finset.mem_filter.mp hi
    have hiLt := mem_range.mp hiN
    by_cases small : i < K+2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_range.mpr small))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hjN : j ∈ range (2*N) := mem_range.mpr (by omega)
    by_cases even : 2 ∣ A j
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨j,mem_filter.mpr ⟨hjN,even,?_⟩,rfl⟩
      by_contra! bounded
      have jK : K ≤ j := by omega
      have hj : 1 ≤ j := by omega
      have pos : 0 < A j := (gt_one j hj).trans' (by decide : 0 < 1)
      have e : A j ≠ u := fun he => absent (Finset.mem_image.mpr ⟨j,hjN,he⟩)
      have cop : u.Coprime (A j) := hu.coprime_iff_not_dvd.mpr (by
        rintro ⟨b,hb⟩
        have bpos : 0 < b := by by_contra! h; simp_all
        have b2 : 2 ≤ b := by
          by_contra! h
          have beq : b=1 := by omega
          exact e (by simpa only [beq, mul_one] using hb)
        have := Nat.mul_le_mul_left u b2
        omega)
      have unused : u ∉ history j := by
        intro hm
        obtain ⟨a,ha,eq⟩ := history_mem.mp hm
        exact absent (Finset.mem_image.mpr ⟨a, mem_range.mpr (by omega), eq⟩)
      have choice : u ∈ nextValues (j+1) (history j) (A j) := by
        exact ⟨hu.pos,unused,by simpa [not_le.mpr (high j jK even)] using cop⟩
      have leu := (greedy j hj).2 u choice
      exact (not_lt_of_ge (leu.trans huN)) big
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨j,mem_filter.mpr ⟨hjN,even,odd⟩,rfl⟩))
  have h1 := Finset.card_le_card cover
  have h2 := Finset.card_union_le (range (K+2) ∪ pairOdd.image Nat.succ) (largeEven.image Nat.succ)
  have h3 := Finset.card_union_le (range (K+2)) (pairOdd.image Nat.succ)
  have h4 : (pairOdd.image Nat.succ).card ≤ pairOdd.card := Finset.card_image_le
  have h5 : (largeEven.image Nat.succ).card ≤ largeEven.card := Finset.card_image_le
  rw [Finset.card_range] at h3
  change _ ≤ K+2+pairOdd.card+largeEven.card
  omega

end Greedy

end

section
namespace Greedy
open Finset Set Filter
open scoped Classical

theorem prime_interval_bound {K N B m : ℕ} (mN : m ≤ N) (hm : 0 < m) (two : 2 ≤ N)
    (hk : 1 ≤ K) (kn : K ≤ 2*N)
    (rule : ∀ i≥K, A i ≤ i+1 ↔ (A i).Coprime m)
    (high : ∀ i≥K, 2 ∣ A i → i+1 < A i)
    (isolated : ∀ i≥K, ¬(2 ∣ A i ∧ 2 ∣ A (i+1)))
    (holes : ((Finset.Icc 1 (2*N)).filter (fun z=> z∉Set.range A)).card ≤ B) :
    ((Finset.Ioc N (2*N)).filter Nat.Prime).card ≤ 12*(B+K+1) := by
  let P := (Finset.Ioc N (2*N)).filter Nat.Prime
  let V := (range (2*N)).image A
  let O := (range (2*N)).filter (fun i=>¬2∣A i ∧ ¬2∣A (i+1))
  let E := (range (2*N)).filter (fun i=>2∣A i ∧ 2*N < A i)
  let H := (range (2*N)).filter (fun i=>¬2∣A i ∧ 2*N < A i)
  obtain ⟨oh,eh⟩ := even_bookkeeping kn high isolated holes
  change O.card ≤ _ at oh
  change E.card ≤ _ at eh
  have seen := seen_primes mN two hk rule hm
  change (P ∩ V).card ≤ K+1+O.card+E.card at seen
  change P.card ≤ _
  have split := Finset.card_sdiff_add_card_inter P V
  by_cases missing : (P \ V).Nonempty
  · obtain ⟨u,hu⟩ := missing
    obtain ⟨pu,absent⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨bounds,prime⟩ := Finset.mem_filter.mp pu
    obtain ⟨gt,un⟩ := Finset.mem_Ioc.mp bounds
    have odd := odd_excess_bound K N hk high u prime gt un absent
    change H.card ≤ K+2+O.card+E.card at odd
    have exc := prefix_excess (2*N)
    have cover : (range (2*N)).filter (fun i=>2*N < A i) ⊆ E ∪ H := by
      intro i hi
      obtain ⟨bound,big⟩ := Finset.mem_filter.mp hi
      by_cases e : 2 ∣ A i
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨bound,e,big⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨bound,e,big⟩)
    have cc := (Finset.card_le_card cover).trans (Finset.card_union_le E H)
    have incl : P \ V ⊆ Finset.Icc 1 (2*N) \ V := by
      intro a ha
      obtain ⟨inP,abs⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨lower,upper⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp inP).1
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,upper⟩,abs⟩
    have size := Finset.card_le_card incl
    change (Finset.Icc 1 (2*N) \ V).card=_ at exc
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp missing,Finset.card_empty] at split
    omega

/-- Every even positive integer occurs in the greedy sequence. -/
theorem every_even {m : ℕ} (hm : 0 < m) (ev : 2 ∣ m) : m ∈ Set.range A := by
  by_contra miss
  obtain ⟨K0,rule⟩ := eventually_atTop.mp (missing_rule hm miss)
  let K := K0+2
  have low (i : ℕ) (hi : K ≤ i) := rule i (by dsimp [K] at hi; omega)
  have high (i : ℕ) (hi : K ≤ i) (e : 2 ∣ A i) : i+1 < A i := by
    by_contra! l
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,e,ev⟩) ((low i hi).mp l)
  have isolated (i : ℕ) (hi : K ≤ i) : ¬(2∣A i ∧ 2∣A (i+1)) := by
    rintro ⟨e,ee⟩
    have hh := high i hi e
    have cp := (greedy i (by dsimp [K] at hi; omega)).1.2.2
    rw [if_neg (not_le.mpr hh)] at cp
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,ee,e⟩) cp
  let D := 2^((m+1).primesBelow.card)
  let C := 12*(D+K+1)
  have freq := OMA.Greedy.frequently_many_dyadic_primes_sqrt C
  obtain ⟨k,ksize,many⟩ := Filter.frequently_atTop.mp freq (m+K+2)
  let N := 2^k
  have ge : k < N := k.lt_two_pow_self
  have nn : 2*N=2^(k+1) := by dsimp [N]; rw [pow_succ,Nat.mul_comm]
  have bound := prime_interval_bound (K:=K) (N:=N) (by omega) hm (by omega)
    (by dsimp [K]; omega) (by omega) low high isolated (missing_count hm miss (2*N))
  change ((Finset.Ioc N (2*N)).filter Nat.Prime).card ≤ 12*(D*(2*N).sqrt+K+1) at bound
  have cmp : 12*(D*(2*N).sqrt+K+1) ≤ C*((2*N).sqrt+1) := by dsimp [C]; nlinarith
  have upper := bound.trans cmp
  rw [nn] at upper
  exact (not_le.mpr many) upper

end Greedy

end

section
namespace Greedy
open Finset Filter Set
open OMA.S_oeis_a399681

/-- The first visited multiple of a new prime q is either q or r q, where r
divides the preceding low term. In the latter case both r and q are coprime
to the omitted number. -/
theorem first_multiple_split {m q j : ℕ} (pr : q.Prime) (qm : q.Coprime m)
    (hj : 1 ≤ j) (rule : A j ≤ j+1 ↔ (A j).Coprime m)
    (old : ∀ i ≤ j, ¬q ∣ A i) (hits : q ∣ A (j+1)) :
    A (j+1)=q ∨ ((A (j+1)).Coprime m ∧ 2*q ≤ A (j+1)) := by
  have unseen (x : ℕ) (div : q∣x) : x∉history j := fun hx => by
    obtain ⟨i,hi,eq⟩ := history_mem.mp hx
    exact old i hi (eq ▸ div)
  have choice := (greedy j hj).1.2.2
  by_cases low : A j ≤ j+1
  · rw [if_pos low] at choice
    obtain ⟨r,rp,rnext,rprev⟩ := Nat.Prime.not_coprime_iff_dvd.mp choice
    have distinct : r ≠ q := by rintro rfl; exact old j le_rfl rprev
    have div := Nat.Prime.dvd_mul_of_dvd_ne distinct rp pr rnext hits
    have eligible : r*q ∈ nextValues (j+1) (history j) (A j) := by
      refine ⟨Nat.mul_pos rp.pos pr.pos, unseen _ (dvd_mul_left _ _),?_⟩
      rw [if_pos low]
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,rp,dvd_mul_right _ _,rprev⟩
    have eq := le_antisymm ((greedy j hj).2 _ eligible) (Nat.le_of_dvd (term_pos _) div)
    rw [eq]
    exact Or.inr ⟨(Nat.Coprime.of_dvd_left rprev (rule.mp low)).mul_left qm,
      Nat.mul_le_mul_right q rp.two_le⟩
  · rw [if_neg low] at choice
    have eligible : q ∈ nextValues (j+1) (history j) (A j) :=
      ⟨pr.pos,unseen _ dvd_rfl,by rw [if_neg low]; exact Nat.Coprime.of_dvd_left hits choice⟩
    exact Or.inl (le_antisymm ((greedy j hj).2 _ eligible) (Nat.le_of_dvd (term_pos _) hits))

/-- If the first multiple is q itself then the next term is exactly 2q. -/
theorem first_prime_successor {m q i : ℕ} (pr : q.Prime) (qm : q.Coprime m)
    (hi : 1 ≤ i) (rule : A i ≤ i+1 ↔ (A i).Coprime m)
    (old : ∀ j < i, ¬q ∣ A j) (eq : A i=q) : A (i+1)=2*q := by
  have low := rule.mpr (eq ▸ qm)
  have unseen : 2*q ∉ history i := by
    intro seen
    obtain ⟨j,hj,val⟩ := history_mem.mp seen
    by_cases ji : j=i
    · rw [ji,eq] at val
      have := pr.pos
      omega
    · exact old j (by omega) (val ▸ dvd_mul_left _ _)
  have el : 2*q ∈ nextValues (i+1) (history i) (A i) :=
    ⟨by have := pr.pos; omega,unseen,by rw [if_pos low,eq]; exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,pr,dvd_mul_left _ _,dvd_rfl⟩⟩
  have up := (greedy i hi).2 _ el
  have hn := (greedy i hi).1.2.2
  rw [if_pos low,eq] at hn
  have div : q∣A (i+1) := by
    by_contra h
    exact hn (pr.coprime_iff_not_dvd.mpr h).symm
  obtain ⟨v,ev⟩ := div
  have ne : A (i+1)≠q := fun h => by have := injective (h.trans eq.symm); omega
  have vp : 2 ≤ v := by
    by_contra! h
    interval_cases v
    · simp only [Nat.mul_zero] at ev; have := term_pos (i+1); omega
    · simp only [Nat.mul_one] at ev; exact ne ev
  have := Nat.mul_le_mul_left q vp
  omega

/-- At a high term with one-based index T+1, a large new prime in the top
half has not divided any earlier term, including the current high term. -/
theorem late_prime_unseen_at_high {m q T K : ℕ} (p : q.Prime) (qm : q.Coprime m)
    (two : Nat.Coprime 2 m) (half : T+1 < 2*q)
    (early : ∀ j ≤ K+1, ¬q ∣ A j)
    (rule : ∀ j ≥ K, A j ≤ j+1 ↔ (A j).Coprime m) (high : T+1 < A T) :
    ∀ j ≤ T, ¬q ∣ A j := by
  intro j jt div
  let existsHit : ∃ i, q∣A i := ⟨j,div⟩
  let i := Nat.find existsHit
  have first : q∣A i := Nat.find_spec existsHit
  have it : i ≤ T := (Nat.find_min' existsHit div).trans jt
  have old : ∀ t < i, ¬q∣A t := fun t h => Nat.find_min existsHit h
  have ki : K+1 < i := by by_contra! h; exact early i h first
  obtain ⟨u,iu⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
  change i = u+1 at iu
  have start : A (u+1)=q ∨ ((A (u+1)).Coprime m ∧ 2*q ≤ A (u+1)) := first_multiple_split p qm (j:=u) (by omega) (rule u (by omega))
    (fun t ht => old t (by omega)) (by rw [←iu]; exact first)
  rw [←iu] at start
  rcases start with eq|⟨cop,big⟩
  · have low := (rule i (by omega)).mpr (eq ▸ qm)
    have ilt : i < T := by
      by_contra! h
      have eqT : i=T := by omega
      rw [eqT] at low
      omega
    have successor := first_prime_successor p qm (by omega) (rule i (by omega)) old eq
    have low' := (rule (i+1) (by omega)).mpr (successor ▸ two.mul_left qm)
    omega
  · have low := (rule i (by omega)).mpr cop
    omega

theorem odd_high_followed_low {m : ℕ} (hm : 0 < m) (miss : m∉Set.range A) (two : Nat.Coprime 2 m) :
    ∀ᶠ i : ℕ in atTop, i+1 < A i → A (i+1) ≤ i+2 := by
  obtain ⟨K,rule⟩ := eventually_atTop.mp (missing_rule hm miss)
  let B := (range (K+2)).sup A + m + 2
  filter_upwards [eventually_ge_atTop (2*B+2)] with i hi
  intro high
  obtain ⟨q,p,gt,ub⟩ := Nat.exists_prime_lt_and_le_two_mul ((i+1)/2) (by omega)
  have large : B < q := by omega
  have old : ∀ j ≤ K+1, ¬q∣A j := by
    intro j h div
    have key := Nat.le_of_dvd (term_pos j) div
    have hi := le_sup (f:=A) (mem_range.mpr (show j < K+2 by omega))
    dsimp only [B] at large
    omega
  have nq : ¬q∣m := by intro div; have := Nat.le_of_dvd hm div; dsimp only [B] at large; omega
  have fresh := late_prime_unseen_at_high p (p.coprime_iff_not_dvd.mpr nq) two (by omega) old rule high
  have el : q ∈ nextValues (i+1) (history i) (A i) := by
    refine ⟨p.pos,?_,?_⟩
    · intro used
      obtain ⟨j,jh,val⟩ := history_mem.mp used
      exact fresh j jh (val ▸ dvd_rfl)
    · rw [if_neg (not_le.mpr high)]
      exact p.coprime_iff_not_dvd.mpr (fresh i le_rfl)
  exact ((greedy i (by omega)).2 _ el).trans (by omega)

end Greedy

end

section
namespace Greedy
open Finset Filter Set
open OMA.S_oeis_a399681

/-- Two distinct odd primes cannot divide an omitted value: every power of one
of them must occur. Such a power can follow neither a low nor a high term. -/
theorem odd_missing_singleton {m p : ℕ} (hm : 0 < m) (miss : m∉Set.range A)
    (two : Nat.Coprime 2 m) (pr : p.Prime) (pm : p∣m) : m.primeFactors={p} := by
  by_contra diff
  have all (k : ℕ) : p^(k+1)∈Set.range A := by
    by_contra absent
    have eq := missing_support hm miss (pow_pos pr.pos _) absent
    exact diff (eq.trans (Nat.primeFactors_prime_pow (by omega) pr))
  have recur := visits (F:=fun j : ℕ => p^(j+1))
    (fun i j eq => by have := (pow_right_strictMono₀ pr.one_lt).injective eq; omega) all
  obtain ⟨K,rule⟩ := eventually_atTop.mp (missing_rule hm miss)
  obtain ⟨L,iso⟩ := eventually_atTop.mp (odd_high_followed_low hm miss two)
  obtain ⟨i,hi,j,eq⟩ := Filter.frequently_atTop.mp recur (K+L+3)
  have div : p∣A i := by rw [eq,pow_succ]; exact dvd_mul_left _ _
  have high : i+1 < A i := lt_of_not_ge (fun h =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pr,div,pm⟩) ((rule i (by omega)).mp h))
  obtain ⟨u,iu⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
  change i = u+1 at iu
  have low : A u ≤ u+1 := by
    by_contra! h
    have b := iso u (by omega) h
    rw [←iu] at b
    omega
  have H := (greedy u (by omega)).1.2.2
  rw [if_pos low,←iu,eq] at H
  obtain ⟨r,rp,rdvd,ru⟩ := Nat.Prime.not_coprime_iff_dvd.mp H
  have re := (Nat.prime_dvd_prime_iff_eq rp pr).mp (rp.dvd_of_dvd_pow rdvd)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,rp,ru,re ▸ pm⟩) ((rule u (by omega)).mp low)
end Greedy

end

section

namespace Greedy
open Filter Finset OMA.S_oeis_a399681

/-- An oversized multiple of p selected after a low term is the first
multiple above the cutoff of some prime r ≤ T/2. Its quotient cannot be four since p is odd. -/
theorem odd_prime_overshoot {p K T i : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hK : 1 ≤ K) (classify : ∀ j ≥ K, A j ≤ j+1 ↔ ¬ p ∣ A j)
    (bounded : ∀ j ≤ K, A j ≤ T) (hi : i < T) (huge : T < A i) :
    ∃ r ∈ ((T/2).primesLE \ ((Finset.Ioc (T/4) (T/3)).filter Nat.Prime)), A i = r*(T/r+1) := by
  have past : K < i := by by_contra! h; exact huge.not_ge (bounded i h)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have jpos : 1 ≤ j := by omega
  have jK : K ≤ j := by omega
  have divp : p ∣ A (j+1) := by
    by_contra h
    have := (classify (j+1) (by omega)).mpr h
    change T < A (j+1) at huge
    omega
  have low : A j ≤ j+1 := by
    by_contra notlow
    have jp : p ∣ A j := by by_contra h; exact notlow ((classify j jK).mpr h)
    have cop : (A (j+1)).Coprime (A j) := by
      simpa [notlow] using (greedy j jpos).1.2.2
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt divp jp cop
  have common : ¬(A (j+1)).Coprime (A j) := by simpa [low] using (greedy j jpos).1.2.2
  obtain ⟨r,hr,rd,ra⟩ := Nat.Prime.not_coprime_iff_dvd.mp common
  have rp : ¬p ∣ r := fun e => (classify j jK).mp low (dvd_trans e ra)
  obtain ⟨b,br⟩ := rd
  have epos : 0 < A (j+1) := Nat.zero_lt_one.trans (gt_one _ (by omega))
  have bpos : 0 < b := by by_contra! h; simp_all
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bpos.ne'
  have pb : p ∣ a+1 := (hp.dvd_mul.mp (br ▸ divp)).resolve_left rp
  have ap : p ≤ a+1 := Nat.le_of_dvd (by omega) pb
  have pa : ¬p ∣ a := by
    intro pd
    have one : p ∣ 1 := (Nat.dvd_add_right pd).mp pb
    exact hp.not_dvd_one one
  have small : r*a ≤ T := by
    by_contra! large
    have empty : r*a ∉ history j := by
      intro hv
      obtain ⟨t,ht,e⟩ := history_mem.mp hv
      by_cases tk : t ≤ K
      · have := bounded t tk; omega
      · have notp : ¬p ∣ A t := by rw [e]; exact fun h => (hp.dvd_mul.mp h).elim rp pa
        have lo := (classify t (by omega)).mpr notp
        omega
    have candidate : r*a ∈ nextValues (j+1) (history j) (A j) :=
      ⟨Nat.mul_pos hr.pos (by omega),empty,by
        rw [if_pos low]
        exact Nat.not_coprime_of_dvd_of_dvd hr.one_lt (dvd_mul_right _ _) ra⟩
    have chosen := (greedy j jpos).2 _ candidate
    rw [br,Nat.mul_succ] at chosen
    have rpos := hr.pos
    omega
  have big : T < r*(a+1) := br ▸ huge
  have eq : T/r = a := (Nat.le_antisymm
    (by have := (Nat.div_lt_iff_lt_mul hr.pos).mpr (by simpa [Nat.mul_comm] using big); omega)
    ((Nat.le_div_iff_mul_le hr.pos).mpr (by simpa [Nat.mul_comm] using small)))
  refine ⟨r,Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨?_,hr⟩,?_⟩, by simpa only [eq] using br⟩
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    exact (Nat.mul_le_mul_left r (by omega : 2 ≤ a)).trans small
  · intro e
    obtain ⟨hmin,hmax⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp e).1
    have t4 : T < 4*r := (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mp hmin |>.trans_eq (Nat.mul_comm _ _)
    have t3 := (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mp hmax
    have b3 : T/r = 3 := Nat.le_antisymm
      (by have := (Nat.div_lt_iff_lt_mul hr.pos).mpr t4; omega)
      ((Nat.le_div_iff_mul_le hr.pos).mpr (by simpa only [Nat.mul_comm] using t3))
    have aa : a=3 := eq.symm.trans b3
    have four : p ∣ (4:ℕ) := by rw [aa] at pb; exact pb
    have pd2 : p ∣ 2 := hp.dvd_of_dvd_pow (n:=2) four
    have := Nat.le_of_dvd (by decide : 0 < 2) pd2
    omega

/-- Under an odd-prime threshold classifier, a sufficiently large prime in the
upper half of a prefix cannot have appeared there. Its next term would be its
double, which must itself be low. -/
theorem late_odd_prime {p K N q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hK : 1 ≤ K)
    (classify : ∀ j ≥ K, A j ≤ j+1 ↔ ¬p ∣ A j)
    (bounded : ∀ j ≤ K, A j ≤ N) (pN : p ≤ N)
    (hq : q.Prime) (hN : N < q) :
    q ∉ (range (2*N)).image A := by
  rintro hpre
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hpre
  have hiN := mem_range.mp hi
  have iK : K < i := by by_contra! h; have := bounded i h; omega
  have qp : ¬p ∣ q := fun e => (show p≠q by omega) ((Nat.prime_dvd_prime_iff_eq hp hq).mp e)
  have tp : ¬p ∣ 2*q := fun e => (hp.dvd_mul.mp e).elim
    (fun t => (show 2 < p by omega).not_ge (Nat.le_of_dvd (by decide) t)) qp
  have low : A i ≤ i+1 := (classify i (by omega)).mpr (eq ▸ qp)
  have unused : 2*q ∉ history i := by
    intro h
    obtain ⟨j,hj,ej⟩ := history_mem.mp h
    by_cases jK : j ≤ K
    · have := bounded j jK; omega
    · have := (classify j (by omega)).mpr (ej ▸ tp); omega
  have eligible : 2*q ∈ nextValues (i+1) (history i) (A i) :=
    ⟨Nat.mul_pos (by decide) hq.pos,unused,by
      rw [if_pos low,eq]
      exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt (dvd_mul_left _ _) dvd_rfl⟩
  have le2 := (greedy i (by omega)).2 _ eligible
  have common := (greedy i (by omega)).1.2.2
  rw [if_pos low,eq] at common
  have qd : q ∣ A (i+1) := by
    by_contra h; exact common (hq.coprime_iff_not_dvd.mpr h).symm
  have pos := Nat.zero_lt_one.trans (gt_one (i+1) (by omega))
  have ne : A (i+1) ≠ q := by intro e; have := injective (e.trans eq.symm); omega
  obtain ⟨b,eb⟩ := qd
  have bt : 2 ≤ b := by
    by_contra! h
    interval_cases b <;> simp_all
  have eq2 : A (i+1) = 2*q := le_antisymm le2 (by
    rw [eb,Nat.mul_comm 2 q]; exact Nat.mul_le_mul_left q bt)
  have lc := (classify (i+1) (by omega)).mpr (eq2 ▸ tp)
  omega

/-- For a singleton odd prime support there are no prime values in the upper
half of a long prefix, yet every overshoot is charged to a prime in the lower
half outside a fixed subinterval. -/
theorem singleton_prime_count {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (classify : ∀ᶠ i : ℕ in atTop, A i ≤ i+1 ↔ ¬p ∣ A i) :
    ∀ᶠ N : ℕ in atTop, ((Finset.Ioc N (2*N)).filter Nat.Prime).card +
      ((Finset.Ioc ((2*N)/4) ((2*N)/3)).filter Nat.Prime).card ≤ N.primeCounting := by
  classical
  obtain ⟨k,when⟩ := Filter.eventually_atTop.mp classify
  let K := k+1
  have cl : ∀ i ≥ K, A i ≤ i+1 ↔ ¬p ∣ A i := fun i hi => when i (by dsimp [K] at hi; omega)
  have kpos : 1 ≤ K := by dsimp [K]; omega
  filter_upwards [Filter.eventually_ge_atTop p, Filter.eventually_ge_atTop ((range (K+1)).sup A)] with N pN early
  have bounded (j : ℕ) (hj : j ≤ K) : A j ≤ N :=
    (Finset.le_sup (f:=A) (mem_range.mpr (by omega))).trans early
  let lower := N.primesLE
  let gap := (Finset.Ioc ((2*N)/4) ((2*N)/3)).filter Nat.Prime
  let missed := (Finset.Ioc N (2*N)).filter Nat.Prime
  let excess := (range (2*N)).filter (fun i => 2*N < A i)
  have miss : missed ⊆ Finset.Icc 1 (2*N) \ (range (2*N)).image A := by
    intro q hh
    obtain ⟨bound,hq⟩ := mem_filter.mp hh
    obtain ⟨qn,nq⟩ := Finset.mem_Ioc.mp bound
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hq.one_le,nq⟩,
      late_odd_prime hp hp3 kpos cl bounded pN hq qn⟩
  have charge : excess.image A ⊆ (lower \ gap).image (fun r => r*((2*N)/r+1)) := by
    intro b hb
    obtain ⟨i,hh,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨ihi,above⟩ := Finset.mem_filter.mp hh
    obtain ⟨r,hr,he⟩ := odd_prime_overshoot hp hp3 kpos cl
      (fun j h => (bounded j h).trans (by omega)) (mem_range.mp ihi) above
    by_contra hn
    apply hn
    apply Finset.mem_image.mpr
    exact ⟨r,by simpa [lower,gap] using hr,he.symm⟩
  have hm := Finset.card_le_card miss
  rw [prefix_excess] at hm
  have hh := Finset.card_le_card charge
  rw [Finset.card_image_of_injective _ injective] at hh
  have hc : ((lower \ gap).image (fun r => r*((2*N)/r+1))).card ≤ (lower \ gap).card := Finset.card_image_le
  have sub : gap ⊆ lower := by
    intro r hr
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hr
    have := (Finset.mem_Ioc.mp h1).2
    exact Nat.mem_primesLE.mpr ⟨by omega,h2⟩
  have hg := Finset.card_sdiff_add_card_eq_card sub
  have hl : lower.card=N.primeCounting := Nat.primesLE_card_eq_primeCounting _
  change missed.card + gap.card ≤ N.primeCounting
  change missed.card ≤ excess.card at hm
  omega

end Greedy

end

section

namespace OMA.Greedy
open Finset

/-- Euler's divergence theorem implies the dyadic prime counts, divided by
their lower endpoints, have unbounded partial sums. -/
theorem dyadic_prime_sum_unbounded :
    ¬∃ B : ℝ, ∀ n : ℕ, ∑ k ∈ range n,
      ((((Ioc (2^k) (2^(k+1))).filter Nat.Prime).card : ℝ) / (2:ℝ)^k) ≤ B := by
  rintro ⟨B,bound⟩
  let f (p : ℕ) := (1:ℝ)/p
  let g (k : ℕ) := (((Ioc (2^k) (2^(k+1))).filter Nat.Prime).card : ℝ) / (2:ℝ)^k
  have positive (p : ℕ) : 0 ≤ f p := by dsimp [f]; positivity
  have sum_bound (k : ℕ) : ∑ p ∈ (2^k:ℕ).primesLE, f p ≤ ∑ j ∈ range k, g j := by
    induction k with
    | zero => simp [Nat.primesLE]
    | succ k ih =>
      let block := (Ioc (2^k) (2^(k+1))).filter Nat.Prime
      have union : (2^(k+1):ℕ).primesLE = (2^k:ℕ).primesLE ∪ block := by
        ext p
        simp only [block, Nat.mem_primesLE, mem_union, mem_filter, mem_Ioc]
        have h : (2:ℕ)^k ≤ 2^(k+1) := by simp [pow_succ]
        grind
      have dis : Disjoint (2^k:ℕ).primesLE block := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        exact (mem_Ioc.mp (mem_filter.mp h2).1).1.not_ge (Nat.mem_primesLE.mp h1).1
      rw [sum_range_succ, union, sum_union dis]
      apply add_le_add ih
      have cmp : ∀ p ∈ block, f p ≤ 1/(2:ℝ)^k := by
        intro p hp
        have hl := (mem_Ioc.mp (mem_filter.mp hp).1).1
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hl.le)
      have estimate := Finset.sum_le_sum cmp
      simpa [block, g, div_eq_mul_inv] using estimate
  apply Nat.Primes.not_summable_one_div
  apply (Nat.Primes.summable_iff_summable_ite (fun n => (1:ℝ)/n)).mpr
  apply summable_of_sum_range_le (c:=B) (fun n => by split <;> positivity)
  intro n
  rw [← Finset.sum_filter]
  change ∑ p ∈ (range n).filter Nat.Prime, f p ≤ _
  have inc : (range n).filter Nat.Prime ⊆ (2^n:ℕ).primesLE := by
    intro p hp
    obtain ⟨hp,hpr⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(mem_range.mp hp).le.trans n.lt_two_pow_self.le,hpr⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg inc (fun p _ _ => positive p)).trans
    ((sum_bound n).trans (bound n))

end OMA.Greedy

end

section
open Filter Finset
namespace Greedy

/-- Compare the three overlapping windows on which the recurrence saves primes. -/
theorem no_prime_budget : ¬(∀ᶠ N : ℕ in atTop,
    ((Ioc N (2*N)).filter Nat.Prime).card +
    ((Ioc ((2*N)/4) ((2*N)/3)).filter Nat.Prime).card ≤ N.primeCounting) := by
  classical
  rintro budget
  obtain ⟨K,rule⟩ := eventually_atTop.mp budget
  let block (a b : ℕ) := (Ioc a b).filter Nat.Prime
  let gap (T : ℕ) := block (T/4) (T/3)
  let f (k : ℕ) := ((block (2^k) (2^(k+1))).card : ℝ) / (2:ℝ)^k
  let b (c k : ℕ) := (↑((c*2^k).primeCounting) : ℝ) / (2:ℝ)^k
  let B (k : ℕ) := b 4 k + b 5 k + b 6 k
  have one (c k : ℕ) (hc : 1 ≤ c) (hk : K ≤ k) :
      ((gap (c*2^(k+1))).card : ℝ) / (2:ℝ)^(k+1) ≤ b c k - b c (k+1) := by
    have powb := k.lt_two_pow_self
    have bound := rule (c*2^k) (hk.trans (powb.le.trans (Nat.le_mul_of_pos_left _ hc)))
    have eq : c*2^(k+1) = 2*(c*2^k) := by rw [pow_succ]; ring
    have split := OMA.Greedy.prime_count_split (c*2^k) (2*(c*2^k)) (by omega)
    have h : (c*2^(k+1)).primeCounting + (gap (c*2^(k+1))).card ≤
        2*(c*2^k).primeCounting := by dsimp [gap,block]; rw [eq]; omega
    have hh : (↑((c*2^(k+1)).primeCounting):ℝ) + (gap (c*2^(k+1))).card ≤
        2*(↑((c*2^k).primeCounting):ℝ) := by exact_mod_cast h
    dsimp only [b]
    rw [le_sub_iff_add_le, ←add_div]
    calc
      _ ≤ (2*(↑((c*2^k).primeCounting):ℝ)) / (2:ℝ)^(k+1) :=
        div_le_div_of_nonneg_right (by linarith only [hh]) (by positivity)
      _ = _ := by rw [pow_succ (2:ℝ)]; field_simp
  have cover (x : ℕ) : (block x (2*x)).card ≤
      (gap (4*x)).card + (gap (5*x)).card + (gap (6*x)).card := by
    have sub : block x (2*x) ⊆ (gap (4*x) ∪ gap (5*x)) ∪ gap (6*x) := by
      intro n hn
      simp only [block, gap, mem_filter, mem_Ioc, mem_union] at hn ⊢
      obtain ⟨⟨l,u⟩,pr⟩ := hn
      by_cases t : n ≤ (4*x)/3
      · exact Or.inl (Or.inl ⟨⟨by omega,t⟩,pr⟩)
      by_cases v : n ≤ (5*x)/3
      · exact Or.inl (Or.inr ⟨⟨by omega,v⟩,pr⟩)
      exact Or.inr ⟨⟨by omega,by omega⟩,pr⟩
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have step (k : ℕ) (hk : K ≤ k) : f (k+1) ≤ B k - B (k+1) := by
    have card := cover (2^(k+1))
    have eq : 2^(k+1+1) = 2 * 2^(k+1) := by rw [pow_succ _ (k+1),Nat.mul_comm]
    have cmp : ((block (2^(k+1)) (2^(k+1+1))).card:ℝ) ≤
        ((gap (4*2^(k+1))).card:ℝ) + (gap (5*2^(k+1))).card + (gap (6*2^(k+1))).card := by
      rw [eq]; exact_mod_cast card
    have hh := div_le_div_of_nonneg_right cmp (show 0 ≤ (2:ℝ)^(k+1) by positivity)
    rw [add_div,add_div] at hh
    dsimp only [f,B]
    linarith only [hh,one 4 k (by decide) hk,one 5 k (by decide) hk,one 6 k (by decide) hk]
  have tailBound (n : ℕ) :
      ∑ i ∈ range (K+1+n), f i ≤ (∑ i ∈ range (K+1), f i) + B K - B (K+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [←Nat.add_assoc, sum_range_succ]
      have h := step (K+n) (by omega)
      have h' : f (K+1+n) ≤ B (K+n) - B (K+Nat.succ n) := by
        simpa only [show K+1+n = K+n+1 by omega, Nat.add_succ] using h
      exact (add_le_add ih h').trans_eq (by abel)
  apply OMA.Greedy.dyadic_prime_sum_unbounded
  refine ⟨(∑ i ∈ range (K+1), f i) + B K, fun n => ?_⟩
  change ∑ i ∈ range n, f i ≤ _
  have posB (j : ℕ) : 0 ≤ B j := by dsimp [B,b]; positivity
  have big := tailBound n
  have inc : ∑ i ∈ range n, f i ≤ ∑ i ∈ range (K+1+n), f i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => by dsimp [f]; positivity)
  linarith only [inc,big,posB (K+n)]

end Greedy

end

section
open Filter Finset Set
open Greedy

theorem OMA.solution : type_of% @OMA.S_oeis_a399681.main := by
  intro m hm
  change m ∈ Set.range Greedy.A
  by_contra miss
  have mne : m ≠ 1 := by rintro rfl; exact miss ⟨0,rfl⟩
  have two : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun div => miss (Greedy.every_even hm div))
  obtain ⟨p,pr,pm⟩ := Nat.exists_prime_and_dvd mne
  have p3 : 3 ≤ p := by
    have pn : p ≠ 2 := by rintro rfl; exact (Nat.prime_two.coprime_iff_not_dvd.mp two) pm
    have := pr.two_le
    omega
  have support := Greedy.odd_missing_singleton hm miss two pr pm
  have classify : ∀ᶠ i : ℕ in atTop, A i ≤ i+1 ↔ ¬ p ∣ A i := by
    filter_upwards [Greedy.missing_rule hm miss] with i rule
    rw [rule]
    constructor
    · intro cop div
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pr,div,pm⟩) cop
    · intro no
      by_contra notcop
      obtain ⟨r,rp,ri,rm⟩ := Nat.Prime.not_coprime_iff_dvd.mp notcop
      have rmem := Nat.mem_primeFactors.mpr ⟨rp,rm,hm.ne'⟩
      rw [support,Finset.mem_singleton] at rmem
      exact no (rmem ▸ ri)
  exact Greedy.no_prime_budget (Greedy.singleton_prime_count pr p3 classify)

end
