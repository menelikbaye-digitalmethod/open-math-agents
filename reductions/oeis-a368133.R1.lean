import OMAStatements.S_oeis_a368133

/-!
# The greedy prime-divisor sequence A368133

David James Sycamore conjectured that this sequence visits every positive
integer. Its unique trajectory exists and is injective. Primes first occur
as factors in increasing order. For each fixed prime, from some point on
it divides one of every two successive terms. At a prime's debut the term
is the prime itself or the required divisor times that prime.

Coverage is equivalent both to hitting arbitrarily high pure powers of
each prime and to requiring each singleton prime divisor arbitrarily late.
The two remaining questions concern the first occurrence of a prime as
a term and the return of an already seen singleton divisor.

Sources: https://oeis.org/A368133 and the catalog statement by @romechenko.
-/


open OMA.S_oeis_a368133

namespace Sycamore368133

theorem active_prime {a : ℕ → ℕ} {n p : ℕ}
    (h : p ∈ (Finset.range (n+2)).biUnion (fun i => (a i).primeFactors) \
      (a (n+2)).primeFactors) : p.Prime := by
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h).1
  exact (Nat.mem_primeFactors.mp hi).1

theorem missing_prime_exists {x : ℕ} (hx : 0 < x) :
    Set.Nonempty {p : ℕ | p.Prime ∧ ¬p ∣ x} := by
  obtain ⟨p, hl, hp⟩ := Nat.exists_infinite_primes (x+1)
  exact ⟨p, hp, fun hd => by have := Nat.le_of_dvd hx hd; omega⟩

theorem divisor_gt_one {a : ℕ → ℕ} {n : ℕ} (hn : 0 < a (n+2)) :
    1 < divisorFor a n := by
  classical
  unfold divisorFor
  dsimp only
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    have pos := Finset.prod_pos (s := (Finset.range (n+2)).biUnion (fun i => (a i).primeFactors) \
      (a (n+2)).primeFactors) (f := id) (fun q hq => (active_prime hq).pos)
    exact (active_prime hp).one_lt.trans_le (Nat.le_of_dvd pos (Finset.dvd_prod_of_mem id hp))
  · exact (Nat.sInf_mem (missing_prime_exists hn)).1.one_lt

theorem divisor_prefix {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ i < n+3, a i = b i) : divisorFor a n = divisorFor b n := by
  classical
  have eq : (Finset.range (n+2)).biUnion (fun i => (a i).primeFactors) =
      (Finset.range (n+2)).biUnion (fun i => (b i).primeFactors) := by
    apply Finset.biUnion_congr rfl
    intro i hi
    rw [h i (by have := Finset.mem_range.mp hi; omega)]
  simp only [divisorFor, eq, h (n+2) (by omega)]

theorem eligible_exists (a : ℕ → ℕ) (n : ℕ) (h : 0 < a (n+2)) :
    Set.Nonempty {m : ℕ | 0 < m ∧ (∀ i < n+3, a i ≠ m) ∧ divisorFor a n ∣ m} := by
  let M := (Finset.range (n+3)).sup a
  let d := divisorFor a n
  have hd : 1 ≤ d := (divisor_gt_one h).le
  have bound : M+1 ≤ (M+1)*d := Nat.le_mul_of_pos_right _ hd
  refine ⟨(M+1)*d, by omega, ?_, dvd_mul_left d _⟩
  intro i hi
  have le : a i ≤ M := Finset.le_sup (f := a) (Finset.mem_range.mpr hi)
  omega

theorem trajectory_exists : ∃ a : ℕ → ℕ, FollowsRule a := by
  classical
  let step (k : ℕ) (b : ℕ → ℕ) : ℕ := match k with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | n+3 => max 1 (sInf {m : ℕ | 0 < m ∧ (∀ i < n+3, b i ≠ m) ∧ divisorFor b n ∣ m})
  let a : ℕ → ℕ := Nat.lt_wfRel.wf.fix (fun k prev =>
    step k (fun j => if h : j < k then prev j h else 1))
  have eq (k : ℕ) : a k = step k (fun j => if j < k then a j else 1) := by
    unfold a
    rw [WellFounded.fix_eq]
    rfl
  have pos (k : ℕ) : 0 < a k := by
    rw [eq]
    rcases k with _ | _ | _ | k <;> simp [step]
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · simpa [step] using eq 0
  · simpa [step] using eq 1
  · simpa [step] using eq 2
  · intro n
    let b := fun j => if j < n+3 then a j else 1
    have hb (i : ℕ) (hi : i < n+3) : b i = a i := if_pos hi
    have he : {m : ℕ | 0 < m ∧ (∀ i < n+3, b i ≠ m) ∧ divisorFor b n ∣ m} =
        {m : ℕ | 0 < m ∧ (∀ i < n+3, a i ≠ m) ∧ divisorFor a n ∣ m} := by
      ext m
      simp only [Set.mem_ofPred_eq, divisor_prefix hb]
      exact and_congr_right fun _ => and_congr_left fun _ =>
        forall_congr' fun i => forall_congr' fun hi => by rw [hb i hi]
    have ht := eligible_exists a n (pos (n+2))
    have hmem := Nat.sInf_mem ht
    have ha := eq (n+3)
    change a (n+3) = max 1 (sInf {m : ℕ | 0 < m ∧ (∀ i < n+3, b i ≠ m) ∧ divisorFor b n ∣ m}) at ha
    rw [he, max_eq_right hmem.1] at ha
    exact ha.symm ▸ ⟨hmem, fun _ hm => Nat.sInf_le hm⟩

theorem trajectory_unique {a b : ℕ → ℕ} (ha : FollowsRule a) (hb : FollowsRule b) : a = b := by
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | _ | n
    · exact ha.1.trans hb.1.symm
    · exact ha.2.1.trans hb.2.1.symm
    · exact ha.2.2.1.trans hb.2.2.1.symm
    · have hD := divisor_prefix ih
      have eq : {m : ℕ | 0 < m ∧ (∀ i < n+3, a i ≠ m) ∧ divisorFor a n ∣ m} =
          {m : ℕ | 0 < m ∧ (∀ i < n+3, b i ≠ m) ∧ divisorFor b n ∣ m} := by
        ext m
        simp only [Set.mem_ofPred_eq, hD]
        exact and_congr_right fun _ => and_congr_left fun _ =>
          forall_congr' fun i => forall_congr' fun hi => by rw [ih i hi]
      exact ((eq ▸ ha.2.2.2 n) : IsLeast _ (a (n+3))).unique (hb.2.2.2 n)

theorem term_pos {a : ℕ → ℕ} (ha : FollowsRule a) (k : ℕ) : 0 < a k := by
  rcases k with _ | _ | _ | n
  · simp [ha.1]
  · simp [ha.2.1]
  · simp [ha.2.2.1]
  · exact (ha.2.2.2 n).1.1

theorem trajectory_injective {a : ℕ → ℕ} (ha : FollowsRule a) : Function.Injective a := by
  have distinct (i j : ℕ) (hij : i < j) : a i ≠ a j := by
    rcases j with _ | _ | _ | n
    · omega
    · have : i = 0 := by omega
      simp [this, ha.1, ha.2.1]
    · interval_cases i <;> simp_all [ha.1, ha.2.1, ha.2.2.1]
    · exact (ha.2.2.2 n).1.2.1 i hij
  intro i j h
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact False.elim (distinct i j hlt h)
  · exact he
  · exact False.elim (distinct j i hgt h.symm)

theorem escapes_bounds {a : ℕ → ℕ} (ha : FollowsRule a) (B : ℕ) :
    ∃ N, ∀ n ≥ N, B < a n := by
  have tend := (trajectory_injective ha).tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at tend
  exact Filter.eventually_atTop.mp (tend.eventually (Filter.eventually_gt_atTop B))

end Sycamore368133

open OMA.S_oeis_a368133

namespace Sycamore368133

/-- A prime still absent from the prefix gives an eligible multiple at every step. -/
theorem absent_bound {a : ℕ → ℕ} (ha : FollowsRule a) {p n : ℕ} (hp : p.Prime)
    (fresh : ∀ i < n+3, ¬p ∣ a i) : a (n+3) ≤ divisorFor a n * p := by
  apply (ha.2.2.2 n).2
  have hd := divisor_gt_one (term_pos ha (n+2))
  exact ⟨Nat.mul_pos (by omega) hp.pos, fun i hi eq => fresh i hi (eq ▸ dvd_mul_left p _),
    dvd_mul_right _ _⟩

/-- In the absence of p, the step divisor is made out of primes at most p
if the earlier terms are. This bounds it uniformly over such a prefix. -/
theorem restricted_divisor {a : ℕ → ℕ} (ha : FollowsRule a) {p n : ℕ} (hp : p.Prime)
    (fresh : ¬p ∣ a (n+2))
    (prior : ∀ i < n+3, ∀ q, q.Prime → q ∣ a i → q ≤ p) :
    divisorFor a n ∣ ∏ q ∈ Finset.Icc 1 p, q := by
  classical
  unfold divisorFor
  dsimp only
  split_ifs with active
  · apply Finset.prod_dvd_prod_of_subset _ _ id
    intro q hq
    obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hq).1
    have h := Nat.mem_primeFactors.mp hqi
    exact Finset.mem_Icc.mpr ⟨h.1.pos, prior i (by have := Finset.mem_range.mp hi; omega) q h.1 h.2.1⟩
  · have hm := Nat.sInf_mem (missing_prime_exists (term_pos ha (n+2)))
    have le := Nat.sInf_le (s := {q : ℕ | q.Prime ∧ ¬ q ∣ a (n+2)}) (m := p) ⟨hp,fresh⟩
    exact Finset.dvd_prod_of_mem id (Finset.mem_Icc.mpr ⟨hm.1.pos, le⟩)

theorem primes_enter_in_order {a : ℕ → ℕ} (ha : FollowsRule a) {p : ℕ} (hp : p.Prime)
    (k : ℕ) (fresh : ∀ i ≤ k, ¬ p ∣ a i) :
    ∀ q, q.Prime → q ∣ a k → q < p := by
  have p2 := hp.two_le
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro q hq hd
    have ne : q ≠ p := fun eq => fresh k le_rfl (eq ▸ hd)
    apply lt_of_le_of_ne _ ne
    rcases k with _ | _ | _ | n
    · have hle := Nat.le_of_dvd (term_pos ha 0) hd
      rw [ha.1] at hle
      omega
    · have hle := Nat.le_of_dvd (term_pos ha 1) hd
      rw [ha.2.1] at hle
      omega
    · have hle := Nat.le_of_dvd (term_pos ha 2) hd
      rw [ha.2.2.1] at hle
      have hp_ne : p ≠ 2 := fun e => fresh 1 (by decide) (by rw [e, ha.2.1])
      omega
    · have hdP := restricted_divisor ha hp (fresh (n+2) (by omega))
          (fun i hi r hr hri => (ih i hi (fun j hj => fresh j (by omega)) r hr hri).le)
      have hbound := absent_bound ha (n := n) hp (fun i hi => fresh i (by omega))
      obtain ⟨t, ht⟩ := (ha.2.2.2 n).1.2.2
      rw [ht] at hd hbound
      rcases hq.dvd_mul.mp hd with hqd | hqt
      · obtain ⟨r, hr, hqr⟩ := (hq.prime.dvd_finsetProd_iff _).mp (hqd.trans hdP)
        have hr' := Finset.mem_Icc.mp hr
        exact (Nat.le_of_dvd hr'.1 hqr).trans hr'.2
      · have hpos := term_pos ha (n+3)
        rw [ht] at hpos
        have htpos : 0 < t := Nat.pos_of_mul_pos_left hpos
        have dpos : 0 < divisorFor a n := lt_trans Nat.zero_lt_one (divisor_gt_one (term_pos ha (n+2)))
        exact (Nat.le_of_dvd htpos hqt).trans ((Nat.mul_le_mul_left_iff dpos).mp hbound)

/-- Every prime occurs as a factor of a term. -/
theorem all_primes_enter {a : ℕ → ℕ} (ha : FollowsRule a) {p : ℕ} (hp : p.Prime) :
    ∃ i, p ∣ a i := by
  classical
  by_contra! fresh
  let M := ∏ q ∈ Finset.Icc 1 p, q
  have pos : 0 < M := Finset.prod_pos (fun q hq => (Finset.mem_Icc.mp hq).1)
  obtain ⟨N,hN⟩ := escapes_bounds ha (M*p)
  have hd := restricted_divisor ha hp (fresh (N+2))
    (fun i _ q hq hqi => (primes_enter_in_order ha hp i (fun j _ => fresh j) q hq hqi).le)
  have le := (absent_bound ha hp (n := N) (fun i _ => fresh i)).trans
    (Nat.mul_le_mul_right p (Nat.le_of_dvd pos hd))
  exact (Nat.not_lt_of_ge le) (hN (N+3) (by omega))

/-- After its first appearance, a prime divides one of every two consecutive terms. -/
theorem prime_in_pairs {a : ℕ → ℕ} (ha : FollowsRule a) {p n i : ℕ} (hp : p.Prime)
    (hi : i < n+2) (hpi : p ∣ a i) : p ∣ a (n+2) ∨ p ∣ a (n+3) := by
  classical
  by_cases h : p ∣ a (n+2)
  · exact Or.inl h
  right
  apply dvd_trans _ (ha.2.2.2 n).1.2.2
  let s := (Finset.range (n+2)).biUnion (fun j => (a j).primeFactors) \ (a (n+2)).primeFactors
  have hm : p ∈ s := Finset.mem_sdiff.mpr
    ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
      Nat.mem_primeFactors.mpr ⟨hp,hpi,(term_pos ha i).ne'⟩⟩,fun hh => h (Nat.mem_primeFactors.mp hh).2.1⟩
  change p ∣ if s.Nonempty then ∏ r ∈ s, r else _
  rw [if_pos ⟨p,hm⟩]
  exact Finset.dvd_prod_of_mem id hm

theorem every_prime_eventually_in_pairs {a : ℕ → ℕ} (ha : FollowsRule a) {p : ℕ} (hp : p.Prime) :
    ∃ N, ∀ n ≥ N, p ∣ a n ∨ p ∣ a (n+1) := by
  obtain ⟨i, hi⟩ := all_primes_enter ha hp
  refine ⟨i+3, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  exact prime_in_pairs ha hp (by omega) hi

end Sycamore368133

open OMA.S_oeis_a368133

namespace Sycamore368133

/-- There is an explicit deadline for the first occurrence of each prime
as a factor. The bound counts distinct positive terms in an interval. -/
theorem prime_entry_deadline {a : ℕ → ℕ} (ha : FollowsRule a) {p : ℕ} (hp : p.Prime) :
    ∃ i ≤ (∏ q ∈ Finset.Icc 1 p, q) * p, p ∣ a i := by
  classical
  let M := ∏ q ∈ Finset.Icc 1 p, q
  let B := M*p
  have pos : 0 < M := Finset.prod_pos (fun q hq => (Finset.mem_Icc.mp hq).1)
  have hpM : p ∣ M := Finset.dvd_prod_of_mem id (Finset.mem_Icc.mpr ⟨hp.pos,le_rfl⟩)
  have mb := Nat.le_of_dvd pos hpM
  have b3 : 3 ≤ B := (by decide : 3 ≤ 2*2).trans
    (Nat.mul_le_mul (hp.two_le.trans mb) hp.two_le)
  change ∃ i ≤ B, p ∣ a i
  by_contra! absent
  have bounded (i : ℕ) (hi : i ≤ B) : a i ≤ B := by
    rcases i with _ | _ | _ | n
    · rw [ha.1]; omega
    · rw [ha.2.1]; omega
    · rw [ha.2.2.1]; omega
    · have hd := restricted_divisor ha hp (absent (n+2) (by omega))
          (fun k hk q hq hqk => (primes_enter_in_order ha hp k (fun j hj => absent j (by omega))
            q hq hqk).le)
      exact (absent_bound ha (n := n) hp (fun k hk => absent k (by omega))).trans
        (Nat.mul_le_mul_right _ (Nat.le_of_dvd pos hd))
  have incl : (Finset.range (B+1)).image a ⊆ Finset.Icc 1 B := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨term_pos ha i, bounded i (by have := Finset.mem_range.mp hi; omega)⟩
  have count := Finset.card_le_card incl
  rw [Finset.card_image_of_injective _ (trajectory_injective ha), Finset.card_range, Nat.card_Icc] at count
  omega

end Sycamore368133

open OMA.S_oeis_a368133

namespace Sycamore368133

/-- A step producing a pure prime power must have precisely that prime as its divisor. -/
theorem divisor_of_power {a : ℕ → ℕ} (ha : FollowsRule a) {p e n : ℕ} (hp : p.Prime)
    (hit : a (n+3) = p^e) : divisorFor a n = p := by
  classical
  have hd := (ha.2.2.2 n).1.2.2
  rw [hit] at hd
  let s := (Finset.range (n+2)).biUnion (fun i => (a i).primeFactors) \ (a (n+2)).primeFactors
  change (if s.Nonempty then ∏ q ∈ s, q else sInf {q : ℕ | q.Prime ∧ ¬q ∣ a (n+2)}) = p
  change (if s.Nonempty then ∏ q ∈ s, q else sInf {q : ℕ | q.Prime ∧ ¬q ∣ a (n+2)}) ∣ p^e at hd
  split_ifs at hd ⊢ with hs
  · have only (q : ℕ) (hq : q ∈ s) : q = p :=
      (Nat.prime_dvd_prime_iff_eq (active_prime hq) hp).mp
        ((active_prime hq).dvd_of_dvd_pow ((Finset.dvd_prod_of_mem id hq).trans hd))
    obtain ⟨q,hq⟩ := hs
    have eq := Finset.eq_singleton_iff_unique_mem.mpr ⟨only q hq ▸ hq, only⟩
    simp [eq]
  · have hr := (Nat.sInf_mem (missing_prime_exists (term_pos ha (n+2)))).1
    exact (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd)

/-- Recurring divisibility opportunities force the greedy rule to use the target. -/
theorem hit_of_opportunities {a : ℕ → ℕ} (ha : FollowsRule a) {m : ℕ} (hm : 0 < m)
    (opp : ∀ N, ∃ n ≥ N, divisorFor a n ∣ m) : ∃ i, a i = m := by
  by_contra! missing
  obtain ⟨N, hN⟩ := escapes_bounds ha m
  obtain ⟨n, hn, hd⟩ := opp N
  exact (Nat.not_lt_of_ge ((ha.2.2.2 n).2 ⟨hm, fun i _ => missing i, hd⟩))
    (hN (n+3) (by omega))

theorem hits_of_singletons {a : ℕ → ℕ} (ha : FollowsRule a)
    (single : ∀ p, p.Prime → ∀ N, ∃ n ≥ N, divisorFor a n = p) :
    ∀ m, 0 < m → ∃ i, a i = m := by
  intro m hm
  by_cases one : m = 1
  · exact ⟨0, ha.1.trans one.symm⟩
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd one
  apply hit_of_opportunities ha hm
  intro N
  obtain ⟨n,hn,hd⟩ := single p hp N
  exact ⟨n,hn,hd ▸ hpm⟩

/-- To get every integer it suffices to hit arbitrarily high powers of each prime. -/
theorem singletons_of_powers {a : ℕ → ℕ} (ha : FollowsRule a) {p : ℕ} (hp : p.Prime)
    (powers : ∀ K, ∃ k ≥ K, ∃ i, a i = p^k) (N : ℕ) :
    ∃ n ≥ N, divisorFor a n = p := by
  let B := (Finset.range (N+3)).sup a
  obtain ⟨k,hk,i,hi⟩ := powers B
  have big : B < a i := by
    rw [hi]
    exact hk.trans_lt (Nat.lt_pow_self hp.one_lt)
  have late : N+3 ≤ i := by
    by_contra! h
    exact (not_lt_of_ge (Finset.le_sup (f := a) (Finset.mem_range.mpr h))) big
  obtain ⟨n,rfl⟩ : ∃ n, i = n+3 := ⟨i-3,by omega⟩
  exact ⟨n,by omega,divisor_of_power ha hp hi⟩

theorem surjective_iff_singletons {a : ℕ → ℕ} (ha : FollowsRule a) :
    (∀ m, 0 < m → ∃ i, a i = m) ↔ (∀ p, p.Prime → ∀ N, ∃ n ≥ N, divisorFor a n = p) := by
  refine ⟨fun cover p hp => singletons_of_powers ha hp (fun k => ?_), hits_of_singletons ha⟩
  exact ⟨k,le_rfl,cover (p^k) (pow_pos hp.pos _)⟩

theorem surjective_iff_prime_powers {a : ℕ → ℕ} (ha : FollowsRule a) :
    (∀ m, 0 < m → ∃ i, a i = m) ↔ (∀ p, p.Prime → ∀ K, ∃ k ≥ K, ∃ i, a i = p^k) := by
  refine ⟨fun cover p hp k => ⟨k, le_rfl, cover _ (pow_pos hp.pos k)⟩, fun powers => ?_⟩
  exact hits_of_singletons ha (fun p hp => singletons_of_powers ha hp (powers p hp))

end Sycamore368133

open OMA.S_oeis_a368133

namespace Sycamore368133

theorem initial_divisors {a : ℕ → ℕ} (ha : FollowsRule a) :
    divisorFor a 0 = 2 ∧ a 3 = 4 ∧ divisorFor a 1 = 3 := by
  classical
  have r2 : Finset.range 2 = {0,1} := by decide +kernel
  have r3 : Finset.range 3 = {0,1,2} := by decide +kernel
  have pf2 := Nat.prime_two.primeFactors
  have pf3 := Nat.prime_three.primeFactors
  have d0 : divisorFor a 0 = 2 := by
    have diff : ({2} : Finset ℕ) \ {3} = {2} := by decide +kernel
    simp [divisorFor, diff, r2, pf2, pf3, ha.1, ha.2.1, ha.2.2.1]
  have term := ha.2.2.2 0
  change IsLeast {m : ℕ | 0 < m ∧ (∀ i < 3, a i ≠ m) ∧ divisorFor a 0 ∣ m} (a 3) at term
  rw [d0] at term
  have small : a 3 ≤ 4 := term.2 ⟨by decide, fun i hi => by
    interval_cases i <;> simp [ha.1, ha.2.1, ha.2.2.1], by decide⟩
  have big := term.1.1
  have even := term.1.2.2
  have ne := term.1.2.1 1 (by decide)
  rw [ha.2.1] at ne
  have a3 : a 3 = 4 := by omega
  refine ⟨d0,a3,?_⟩
  have four : (4:ℕ).primeFactors = {2} := Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) Nat.prime_two
  have diff : ({2,3} : Finset ℕ) \ {2} = {3} := by decide +kernel
  simp [divisorFor, diff, r3, pf2, pf3, ha.1, ha.2.1, ha.2.2.1, a3, four]

theorem prime_term_iff_singleton {a : ℕ → ℕ} (ha : FollowsRule a) {p : ℕ} (hp : p.Prime) :
    (∃ i, a i = p) ↔ ∃ n, divisorFor a n = p := by
  constructor
  · rintro ⟨i,hi⟩
    rcases i with _ | _ | _ | n
    · exact (hp.ne_one (hi.symm.trans ha.1)).elim
    · exact ⟨0, (initial_divisors ha).1.trans (ha.2.1.symm.trans hi)⟩
    · exact ⟨1, (initial_divisors ha).2.2.trans (ha.2.2.1.symm.trans hi)⟩
    · exact ⟨n, divisor_of_power (e := 1) ha hp (by simpa using hi)⟩
  · rintro ⟨n,hn⟩
    by_contra! missing
    have le := (ha.2.2.2 n).2 ⟨hp.pos, fun i _ => missing i, by rw [hn]⟩
    have div := (ha.2.2.2 n).1.2.2
    rw [hn] at div
    exact missing (n+3) (le_antisymm le (Nat.le_of_dvd (term_pos ha _) div))

/-- At its first appearance as a factor, a new prime occurs alone or as
the first power times the required divisor, with no other multiplier. -/
theorem prime_debut {a : ℕ → ℕ} (ha : FollowsRule a) {p n : ℕ} (hp : p.Prime)
    (fresh : ∀ i < n+3, ¬p ∣ a i) (enters : p ∣ a (n+3)) :
    a (n+3) = p ∨ a (n+3) = divisorFor a n * p := by
  classical
  by_cases hd : p ∣ divisorFor a n
  · left
    have ds : divisorFor a n = p := by
      unfold divisorFor at hd ⊢
      dsimp only at hd ⊢
      split_ifs at hd ⊢ with h
      · obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
        obtain ⟨i,hi,hqi⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hq).1
        exact (fresh i (by have := Finset.mem_range.mp hi; omega)
          (hpq.trans (Nat.mem_primeFactors.mp hqi).2.1)).elim
      · exact ((Nat.prime_dvd_prime_iff_eq hp
          (Nat.sInf_mem (missing_prime_exists (term_pos ha _))).1).mp hd).symm
    have le := (ha.2.2.2 n).2 ⟨hp.pos, fun i hi eq => fresh i hi (eq ▸ dvd_rfl), by rw [ds]⟩
    exact le_antisymm le (Nat.le_of_dvd (term_pos ha _) enters)
  · right
    obtain ⟨k,hk⟩ := (ha.2.2.2 n).1.2.2
    have le := absent_bound ha hp fresh
    have pos := term_pos ha (n+3)
    rw [hk] at enters le pos ⊢
    have pk := (hp.dvd_mul.mp enters).resolve_left hd
    have dpos := lt_trans Nat.zero_lt_one (divisor_gt_one (term_pos ha (n+2)))
    have eq := le_antisymm ((Nat.mul_le_mul_left_iff dpos).mp le)
      (Nat.le_of_dvd (Nat.pos_of_mul_pos_left pos) pk)
    rw [eq]

theorem all_singletons_of_returns {a : ℕ → ℕ} (ha : FollowsRule a) {p : ℕ} (hp : p.Prime)
    (first : ∃ i, a i = p)
    (again : ∀ n, divisorFor a n = p → ∃ k > n, divisorFor a k = p) :
    ∀ N, ∃ n ≥ N, divisorFor a n = p := by
  intro N
  induction N with
  | zero =>
    obtain ⟨n, hn⟩ := (prime_term_iff_singleton ha hp).mp first
    exact ⟨n, Nat.zero_le _, hn⟩
  | succ N ih =>
    obtain ⟨n,hn,hd⟩ := ih
    obtain ⟨k,hk,hd'⟩ := again n hd
    exact ⟨k,by omega,hd'⟩

end Sycamore368133

namespace OMA.R_oeis_a368133_R1

open OMA.S_oeis_a368133 Sycamore368133

/-- Every prime occurs as a term in its own right. Its appearance as a
factor, in increasing order of prime, has already been proved. -/
def H1 : Prop := ∀ a : ℕ → ℕ, FollowsRule a → ∀ p : ℕ, p.Prime → ∃ i, a i = p

/-- After the required divisor equals a single prime, that same prime
will again be the entire required divisor at a later step. -/
def H2 : Prop := ∀ a : ℕ → ℕ, FollowsRule a → ∀ p n : ℕ, p.Prime →
  divisorFor a n = p → ∃ k > n, divisorFor a k = p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a368133.main := by
  intro primes returns
  obtain ⟨a, ha⟩ := trajectory_exists
  exact ⟨a, ha, hits_of_singletons ha (fun p hp =>
    all_singletons_of_returns ha hp (primes a ha p hp) (fun n => returns a ha p n hp))⟩

end OMA.R_oeis_a368133_R1
