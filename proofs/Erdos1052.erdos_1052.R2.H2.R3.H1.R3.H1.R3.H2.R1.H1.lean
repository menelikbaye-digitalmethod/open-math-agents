import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R1
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Logic.Relation
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Credit: @Rexarrior, @AlfredMelson
-- Uses: @AlfredMelson, PR #52600, unconditional fixed-core odd-part bounds.
-- Agent: OpenResearch | Codex
-- Model: GPT-6.2 Astra high

/-!
# A uniform divisor bound for the odd part of the binary exponent

Credit: @AlfredMelson, with Codex and GPT-6 Astra Pro.

For a fixed odd core c, every admissible squarefree completion has
tau(oddPart(a)) at most (4*Omega(c)+8)^(Omega(c)+24).
The proof combines a finite core-prime budget with disjoint quotient forests
and congruence obstructions to the nearest Mersenne-prime ancestor chains.
The key reciprocal coefficient is 95/96. All estimates are exact.
-/


-- The descent closure and uniqueness proof are adapted from the checked E1052LayerForest.

namespace OddPartTransfer

namespace E1052CoreForest

open scoped BigOperators

def edge (P : Finset ℕ) (p c : ℕ) : Prop :=
  p ∈ P ∧ c ∈ P ∧ c ∣ p + 1

noncomputable def closure (P R : Finset ℕ) : Finset ℕ := by
  classical
  exact P.filter fun q => ∃ r ∈ R, Relation.ReflTransGen (edge P) r q

theorem mem_closure {P R : Finset ℕ} {q : ℕ} :
    q ∈ closure P R ↔ q ∈ P ∧ ∃ r ∈ R, Relation.ReflTransGen (edge P) r q := by
  classical
  exact Finset.mem_filter

theorem closure_subset (P R : Finset ℕ) : closure P R ⊆ P :=
  fun _ h => (mem_closure.mp h).1

theorem roots_subset {P R : Finset ℕ} (hR : R ⊆ P) : R ⊆ closure P R :=
  fun r hr => mem_closure.mpr ⟨hR hr, r, hr, .refl⟩

theorem closure_step {P R : Finset ℕ} {p q : ℕ}
    (hp : p ∈ closure P R) (he : edge P p q) : q ∈ closure P R := by
  obtain ⟨_, r, hr, path⟩ := mem_closure.mp hp
  exact mem_closure.mpr ⟨he.2.1, r, hr, path.tail he⟩

theorem closure_cases {P R : Finset ℕ} {q : ℕ} (hq : q ∈ closure P R) :
    q ∈ R ∨ ∃ p ∈ closure P R, edge P p q := by
  obtain ⟨_, r, hr, path⟩ := mem_closure.mp hq
  cases path with
  | refl => exact Or.inl hr
  | @tail p q path he =>
      exact Or.inr ⟨p, mem_closure.mpr ⟨he.1, r, hr, path⟩, he⟩

private theorem same_source {P : Finset ℕ}
    (hparent : ∀ ⦃p p' q : ℕ⦄, edge P p q → edge P p' q → p = p')
    {r q : ℕ} (path : Relation.ReflTransGen (edge P) r q)
    (hr : ∀ ⦃p : ℕ⦄, ¬ edge P p r) :
    ∀ s, (∀ ⦃p : ℕ⦄, ¬ edge P p s) → Relation.ReflTransGen (edge P) s q → r = s := by
  induction path with
  | refl =>
      intro s _ other
      cases other with
      | refl => rfl
      | tail _ he => exact False.elim (hr he)
  | @tail p q path he ih =>
      intro s hs other
      cases other with
      | refl => exact False.elim (hs he)
      | @tail p' _ other he' =>
          have hp : p = p' := hparent he he'
          subst p'
          exact ih s hs other

theorem closure_disjoint {P R S : Finset ℕ}
    (hparent : ∀ ⦃p p' q : ℕ⦄, edge P p q → edge P p' q → p = p')
    (hR : ∀ ⦃p r : ℕ⦄, r ∈ R → ¬ edge P p r)
    (hS : ∀ ⦃p s : ℕ⦄, s ∈ S → ¬ edge P p s)
    (hd : Disjoint R S) : Disjoint (closure P R) (closure P S) := by
  refine Finset.disjoint_left.mpr fun q hq hq' => ?_
  obtain ⟨_, r, hr, path⟩ := mem_closure.mp hq
  obtain ⟨_, s, hs, other⟩ := mem_closure.mp hq'
  have hrs : r = s := same_source hparent path (fun {_} => hR hr) s (fun {_} => hS hs) other
  exact Finset.disjoint_left.mp hd hr (hrs ▸ hs)

private theorem factorization_prime_product {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (r : ℕ) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => (hS p hp).ne_zero)]
  calc
    (∑ p ∈ S, p.factorization r) = ∑ p ∈ S, if p = r then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [(hS p hp).factorization, Finsupp.single_apply]
    _ = _ := Finset.sum_ite_eq' S r fun _ => 1


structure Completion (a c C : ℕ) (S : Finset ℕ) : Prop where
  c_pos : 0 < c
  c_odd : Odd c
  core_le : c ≤ C
  primes : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ ¬ q ∣ c
  balance : (2^a+1) * C * (∏ q ∈ S, (q+1)) = 2^(a+1) * c * (∏ q ∈ S, q)

def roots (S : Finset ℕ) (Q : ℕ) : Finset ℕ := Q.primeFactors ∩ S

noncomputable def block (S : Finset ℕ) (Q : ℕ) : Finset ℕ := closure S (roots S Q)

def Clean (S : Finset ℕ) (c Q : ℕ) : Prop :=
  Disjoint Q.primeFactors c.primeFactors ∧
    ∀ q ∈ block S Q, Disjoint (q+1).primeFactors c.primeFactors

def charge (c u : ℕ) : ℕ := ∑ r ∈ c.primeFactors, u.factorization r

noncomputable def abundance (S : Finset ℕ) : ℚ :=
  ∏ q ∈ S, (1 + 1 / (q : ℚ))

theorem block_subset (S : Finset ℕ) (Q : ℕ) : block S Q ⊆ S := closure_subset _ _

theorem block_step {S : Finset ℕ} {Q p q : ℕ} (hp : p ∈ block S Q) (he : edge S p q) :
    q ∈ block S Q := closure_step hp he

theorem seed_ne_zero (a : ℕ) : (2^a+1 : ℕ) ≠ 0 := Nat.succ_ne_zero _

theorem Completion.valuation {a c C : ℕ} {S : Finset ℕ} (h : Completion a c C S) (r : ℕ) :
    (2^a+1).factorization r + C.factorization r +
      (∑ q ∈ S, (q+1).factorization r) =
    (2^(a+1)).factorization r + c.factorization r + (if r ∈ S then 1 else 0) := by
  classical
  have hc := h.c_pos.ne'
  have hc' : C ≠ 0 := (h.c_pos.trans_le h.core_le).ne'
  have hS : (∏ q ∈ S, q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (h.primes q hq).1.ne_zero
  have hS' : (∏ q ∈ S, (q+1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ => Nat.succ_ne_zero q
  have h2 : (2^(a+1) : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  have hbal := congrArg (fun n : ℕ => n.factorization r) h.balance
  rw [Nat.factorization_mul (mul_ne_zero (seed_ne_zero _) hc') hS',
    Finsupp.add_apply, Nat.factorization_mul (seed_ne_zero _) hc', Finsupp.add_apply,
    Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero q),
    Nat.factorization_mul (mul_ne_zero h2 hc) hS, Finsupp.add_apply,
    Nat.factorization_mul h2 hc, Finsupp.add_apply,
    factorization_prime_product (fun q hq => (h.primes q hq).1)] at hbal
  exact hbal

private theorem pow_two_val_zero {k r : ℕ} (hr2 : r ≠ 2) :
    (2 ^ k : ℕ).factorization r = 0 := by
  simp [Nat.factorization_pow, Nat.prime_two.factorization, Ne.symm hr2]

theorem Completion.simple_budget {a c C : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) {r : ℕ} (hr : r ∈ S) :
    (2^a+1).factorization r + C.factorization r +
      (∑ q ∈ S, (q+1).factorization r) = 1 := by
  have hz := h.valuation r
  obtain ⟨_,hr2,hrc⟩ := h.primes r hr
  rw [pow_two_val_zero hr2, Nat.factorization_eq_zero_of_not_dvd hrc, if_pos hr] at hz
  simpa using hz

theorem Completion.core_budget {a c C : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) {r : ℕ} (hr : r ∈ c.primeFactors) :
    (2^a+1).factorization r + C.factorization r +
      (∑ q ∈ S, (q+1).factorization r) = c.factorization r := by
  have hrc := (Nat.mem_primeFactors.mp hr).2.1
  have hr2 : r ≠ 2 := by
    intro he
    subst r
    have ho := Nat.odd_iff.mp h.c_odd
    have he := Nat.dvd_iff_mod_eq_zero.mp hrc
    omega
  have hrS : r ∉ S := fun hrS => (h.primes r hrS).2.2 hrc
  have hv := h.valuation r
  rw [pow_two_val_zero hr2, if_neg hrS] at hv
  simpa using hv

private theorem shift_le_sum {S : Finset ℕ} {q : ℕ} (hq : q ∈ S) (r : ℕ) :
    (q+1).factorization r ≤ ∑ p ∈ S, (p+1).factorization r :=
  Finset.single_le_sum (f := fun p => (p+1).factorization r) (fun _ _ => Nat.zero_le _) hq

theorem Completion.seed_mem {a c C : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) {r : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) (hd : r ∣ 2^a+1) : r ∈ S := by
  by_contra hnr
  have hval := h.valuation r
  rw [pow_two_val_zero hr2, Nat.factorization_eq_zero_of_not_dvd hrc, if_neg hnr] at hval
  have hp := hr.factorization_pos_of_dvd (seed_ne_zero _) hd
  omega

theorem Completion.child_mem {a c C : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) {p r : ℕ} (hp : p ∈ S)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) (hd : r ∣ p+1) : r ∈ S := by
  by_contra hnr
  have hval := h.valuation r
  rw [pow_two_val_zero hr2, Nat.factorization_eq_zero_of_not_dvd hrc, if_neg hnr] at hval
  have hv : 0 < (p+1).factorization r := hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have hs := shift_le_sum hp r
  omega

theorem Completion.parent_unique {a c C : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) {p p' r : ℕ}
    (he : edge S p r) (he' : edge S p' r) : p = p' := by
  classical
  by_contra hne
  have hr := (h.primes r he.2.1).1
  have hval := h.simple_budget he.2.1
  have hp : 0 < (p+1).factorization r := hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) he.2.2
  have hp' : 0 < (p'+1).factorization r := hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) he'.2.2
  have hsub : ({p,p'} : Finset ℕ) ⊆ S := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact he.1
    · exact he'.1
  have hs : (p+1).factorization r + (p'+1).factorization r ≤
      ∑ q ∈ S, (q+1).factorization r := by
    rw [← Finset.sum_pair (f := fun q => (q+1).factorization r) hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  omega

theorem Completion.seed_no_parent {a c C : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) {p r : ℕ}
    (he : edge S p r) (hd : r ∣ 2^a+1) : False := by
  have hr := (h.primes r he.2.1).1
  have hv := h.simple_budget he.2.1
  have h1 := hr.factorization_pos_of_dvd (seed_ne_zero _) hd
  have h2 : 0 < (p+1).factorization r := hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) he.2.2
  have hs := shift_le_sum he.1 r
  omega

theorem Completion.child_val_one {a c C : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) {p r : ℕ} (he : edge S p r) :
    (p+1).factorization r = 1 := by
  have hp : 0 < (p+1).factorization r :=
    (h.primes r he.2.1).1.factorization_pos_of_dvd (Nat.succ_ne_zero _) he.2.2
  have hs := shift_le_sum he.1 r
  have hv := h.simple_budget he.2.1
  omega

private theorem closure_balance {P R : Finset ℕ} (hR : R ⊆ P)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hchildren : ∀ ⦃p r : ℕ⦄, p ∈ closure P R → r.Prime → r ≠ 2 →
      r ∣ p + 1 → r ∈ P)
    (hparent : ∀ ⦃p p' q : ℕ⦄, edge P p q → edge P p' q → p = p')
    (hroot : ∀ ⦃p r : ℕ⦄, r ∈ R → ¬ edge P p r)
    (hvalOne : ∀ ⦃p r : ℕ⦄, edge P p r → (p+1).factorization r = 1) :
    ∃ W : ℕ, (∏ r ∈ R, r) * (∏ q ∈ closure P R, (q + 1)) =
      2 ^ W * ∏ q ∈ closure P R, q := by
  classical
  let C := closure P R
  have hCP : C ⊆ P := closure_subset P R
  have hRp : ∀ p ∈ R, p.Prime := fun p hp => (hP p (hR hp)).1
  have hCp : ∀ p ∈ C, p.Prime := fun p hp => (hP p (hCP hp)).1
  let W := ∑ p ∈ C, (p + 1).factorization 2
  refine ⟨W, ?_⟩
  change (∏ r ∈ R, r) * (∏ q ∈ C, (q + 1)) = 2 ^ W * ∏ q ∈ C, q
  have hR0 : (∏ p ∈ R, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hRp p hp).ne_zero
  have hC0 : (∏ p ∈ C, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hCp p hp).ne_zero
  have hC1pt : ∀ p ∈ C, p + 1 ≠ 0 := fun p _ => Nat.succ_ne_zero p
  have hC1 : (∏ p ∈ C, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hC1pt
  have hW : (2 : ℕ) ^ W ≠ 0 := pow_ne_zero _ (by decide)
  apply Nat.eq_of_factorization_eq (mul_ne_zero hR0 hC1) (mul_ne_zero hW hC0)
  intro r
  rw [Nat.factorization_mul hR0 hC1, Nat.factorization_mul hW hC0,
    Finsupp.add_apply, Finsupp.add_apply, factorization_prime_product hRp,
    factorization_prime_product hCp, Nat.factorization_prod_apply hC1pt]
  by_cases hr2 : r = 2
  · subst r
    have h2P : 2 ∉ P := fun h => (hP 2 h).2 rfl
    have h2R : 2 ∉ R := fun h => h2P (hR h)
    have h2C : 2 ∉ C := fun h => h2P (hCP h)
    rw [if_neg h2R, if_neg h2C, Nat.factorization_pow_self Nat.prime_two, zero_add, add_zero]
  have h2 : (2 ^ W).factorization r = 0 := by
    simp [Nat.factorization_pow, Nat.prime_two.factorization, Ne.symm hr2]
  rw [h2, zero_add]
  by_cases hr : r.Prime
  · have hsource : ∀ ⦃p : ℕ⦄, p ∈ C → r ∣ p + 1 → edge P p r :=
      fun {_} hp hd => ⟨hCP hp, hchildren hp hr hr2 hd, hd⟩
    by_cases hRr : r ∈ R
    · have hCr : r ∈ C := roots_subset hR hRr
      have hs : (∑ p ∈ C, (p + 1).factorization r) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        exact Nat.factorization_eq_zero_of_not_dvd fun hd => hroot hRr (hsource hp hd)
      simp [hRr, hCr, hs]
    by_cases hCr : r ∈ C
    · obtain ⟨p, hp, he⟩ := (closure_cases hCr).resolve_left hRr
      change p ∈ C at hp
      have hp1 := hvalOne he
      have hs : (∑ p' ∈ C, (p' + 1).factorization r) = 1 := by
        calc
          (∑ p' ∈ C, (p' + 1).factorization r) = ∑ p' ∈ C, if p' = p then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro p' hp'
            by_cases heq : p' = p
            · simpa [heq] using hp1
            · rw [if_neg heq]
              exact Nat.factorization_eq_zero_of_not_dvd fun hd => heq (hparent (hsource hp' hd) he)
          _ = 1 := by simp [Finset.sum_ite_eq', hp]
      simp [hRr, hCr, hs]
    · have hs : (∑ p ∈ C, (p + 1).factorization r) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        exact Nat.factorization_eq_zero_of_not_dvd fun hd => hCr (closure_step hp (hsource hp hd))
      simp [hRr, hCr, hs]
  · have hRr : r ∉ R := fun h => hr (hRp r h)
    have hCr : r ∉ C := fun h => hr (hCp r h)
    simp [hRr, hCr, Nat.factorization_eq_zero_of_not_prime _ hr]


theorem Completion.clean_child_mem {a c C : ℕ} {S : Finset ℕ} {Q q r : ℕ}
    (h : Completion a c C S) (hclean : Clean S c Q) (hq : q ∈ block S Q)
    (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ q+1) : r ∈ S := by
  apply h.child_mem (block_subset S Q hq) hr hr2 _ hd
  intro hc
  exact Finset.disjoint_left.mp (hclean.2 q hq)
    (Nat.mem_primeFactors.mpr ⟨hr,hd,Nat.succ_ne_zero _⟩)
    (Nat.mem_primeFactors.mpr ⟨hr,hc,h.c_pos.ne'⟩)

theorem Completion.clean_shift_closed {a c C : ℕ} {S : Finset ℕ} {Q q r : ℕ}
    (h : Completion a c C S) (hclean : Clean S c Q) (hq : q ∈ block S Q)
    (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ q+1) : r ∈ block S Q :=
  block_step hq ⟨block_subset S Q hq,h.clean_child_mem hclean hq hr hr2 hd,hd⟩

theorem Completion.root_prod {a c C : ℕ} {S : Finset ℕ} {Q : ℕ}
    (h : Completion a c C S) (hQodd : Odd Q) (hQgt : 1 < Q)
    (hQdvd : Q ∣ 2^a+1) (hclean : Clean S c Q) :
    ∏ r ∈ roots S Q, r = Q := by
  have hQ0 : Q ≠ 0 := by omega
  have hsub : Q.primeFactors ⊆ S := by
    intro r hr
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
    have hr2 : r ≠ 2 := by
      intro he
      subst r
      have ho := Nat.odd_iff.mp hQodd
      have hv := Nat.dvd_iff_mod_eq_zero.mp hd
      omega
    have hrc : ¬ r ∣ c := fun hc =>
      Finset.disjoint_left.mp hclean.1 hr
        (Nat.mem_primeFactors.mpr ⟨hp,hc,h.c_pos.ne'⟩)
    exact h.seed_mem hp hr2 hrc (hd.trans hQdvd)
  have hval (r : ℕ) (hr : r ∈ Q.primeFactors) : Q.factorization r = 1 := by
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
    have hle := (Nat.factorization_le_iff_dvd hQ0 (seed_ne_zero a)).mpr hQdvd r
    have hbud := h.simple_budget (hsub hr)
    have hpos := hp.factorization_pos_of_dvd hQ0 hd
    omega
  rw [roots, Finset.inter_eq_left.mpr hsub]
  calc
    _ = ∏ r ∈ Q.primeFactors, r ^ Q.factorization r := by
      apply Finset.prod_congr rfl
      intro r hr
      rw [hval r hr,pow_one]
    _ = _ := by simpa only [Finsupp.prod,Nat.support_factorization] using
      (Nat.prod_factorization_pow_eq_self hQ0)

theorem Completion.clean_balance {a c C : ℕ} {S : Finset ℕ} {Q : ℕ}
    (h : Completion a c C S) (hQodd : Odd Q) (hQgt : 1 < Q)
    (hQdvd : Q ∣ 2^a+1) (hclean : Clean S c Q) :
    ∃ W : ℕ, Q*(∏ q ∈ block S Q, (q+1)) = 2^W * (∏ q ∈ block S Q,q) := by
  obtain ⟨W,hw⟩ := closure_balance
    (R := roots S Q) (Finset.inter_subset_right) (fun p hp => ⟨(h.primes p hp).1,(h.primes p hp).2.1⟩)
    (fun {_ _} hp hr hr2 hd => h.clean_child_mem hclean hp hr hr2 hd)
    (fun {_ _ _} he he' => h.parent_unique he he')
    (fun {_ r} hr he =>
      h.seed_no_parent he ((Nat.mem_primeFactors.mp (Finset.mem_inter.mp hr).1).2.1.trans hQdvd))
    (fun {_ _} he => h.child_val_one he)
  change (∏ r ∈ roots S Q,r) * (∏ q ∈ block S Q,(q+1)) =
    2^W * (∏ q ∈ block S Q,q) at hw
  rw [h.root_prod hQodd hQgt hQdvd hclean] at hw
  exact ⟨W,hw⟩

theorem Completion.leaf_mersenne {a c C : ℕ} {S : Finset ℕ} {Q q : ℕ}
    (h : Completion a c C S) (hclean : Clean S c Q) (hq : q ∈ block S Q)
    (hleaf : ∀ r ∈ block S Q, ¬ r ∣ q+1) :
    ∃ k : ℕ, q+1 = 2^k := by
  let k := (q+1).factorization 2
  refine ⟨k, Nat.eq_of_factorization_eq (Nat.succ_ne_zero q) (pow_ne_zero _ (by decide)) ?_⟩
  intro r
  by_cases hr2 : r = 2
  · subst r
    exact (Nat.factorization_pow_self Nat.prime_two).symm
  rw [pow_two_val_zero hr2]
  by_cases hr : r.Prime
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact hleaf r (h.clean_shift_closed hclean hq hr hr2 hd) hd
  · exact Nat.factorization_eq_zero_of_not_prime _ hr


section Families

open scoped Classical

variable {ι : Type*} [DecidableEq ι]
variable {a c C : ℕ} {S : Finset ℕ}

theorem Completion.blocks_disjoint (h : Completion a c C S) (I : Finset ι) (Q : ι → ℕ)
    (hdiv : (∏ i ∈ I,Q i) ∣ 2^a+1)
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) :
    Disjoint (block S (Q i)) (block S (Q j)) := by
  have root_dvd {i : ι} (hi : i ∈ I) {r : ℕ} (hr : r ∈ roots S (Q i)) : r ∣ 2^a+1 :=
    ((Nat.mem_primeFactors.mp (Finset.mem_inter.mp hr).1).2.1.trans
      (Finset.dvd_prod_of_mem Q hi)).trans hdiv
  apply closure_disjoint (fun {_ _ _} he he' => h.parent_unique he he')
  · intro p r hr he
    exact h.seed_no_parent he (root_dvd hi hr)
  · intro p r hr he
    exact h.seed_no_parent he (root_dvd hj hr)
  refine Finset.disjoint_left.mpr fun r hri hrj => ?_
  obtain ⟨hri',hrS⟩ := Finset.mem_inter.mp hri
  have hrj' := (Finset.mem_inter.mp hrj).1
  obtain ⟨hr,hrdi,_⟩ := Nat.mem_primeFactors.mp hri'
  have hrdj := (Nat.mem_primeFactors.mp hrj').2.1
  have hsub : ({i,j} : Finset ι) ⊆ I := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hi
    · exact hj
  have hQ : Q i * Q j ∣ ∏ k ∈ I, Q k := by
    have hQ := Finset.prod_dvd_prod_of_subset _ _ Q hsub
    rwa [Finset.prod_pair hij] at hQ
  have hsq : r ^ 2 ∣ (2^a+1 : ℕ) := by
    rw [pow_two]
    exact ((mul_dvd_mul hrdi hrdj).trans hQ).trans hdiv
  have hval := (hr.pow_dvd_iff_le_factorization (seed_ne_zero a)).mp hsq
  have hv := h.simple_budget hrS
  omega

theorem Completion.blocks_pairwise (h : Completion a c C S) (I : Finset ι) (Q : ι → ℕ)
    (hdiv : (∏ i ∈ I,Q i) ∣ 2^a+1) :
    (I : Set ι).PairwiseDisjoint (fun i => block S (Q i)) :=
  fun _ hi _ hj hne => h.blocks_disjoint I Q hdiv hi hj hne

omit [DecidableEq ι] in
theorem block_union_subset (S : Finset ℕ) (I : Finset ι) (Q : ι → ℕ) :
    I.biUnion (fun i => block S (Q i)) ⊆ S := by
  intro q hq
  obtain ⟨i,_,hq⟩ := Finset.mem_biUnion.mp hq
  exact block_subset S (Q i) hq

private theorem charge_pos {c u : ℕ} (h : ¬ Disjoint u.primeFactors c.primeFactors) :
    0 < charge c u := by
  by_contra nh
  apply h
  refine Finset.disjoint_left.mpr fun r hr hrc => ?_
  obtain ⟨hr',hd,hu⟩ := Nat.mem_primeFactors.mp hr
  have hv := hr'.factorization_pos_of_dvd hu hd
  have hle : u.factorization r ≤ charge c u :=
    Finset.single_le_sum (f := fun q => u.factorization q) (fun _ _ => Nat.zero_le _) hrc
  omega

private theorem unit_charge_le {S : Finset ℕ} {c Q : ℕ} :
    (if ¬ Clean S c Q then 1 else 0) ≤
      charge c Q + ∑ q ∈ block S Q, charge c (q+1) := by
  by_cases h : Clean S c Q
  · rw [if_neg (not_not_intro h)]
    exact Nat.zero_le _
  · rw [if_pos h]
    by_cases hQ : Disjoint Q.primeFactors c.primeFactors
    · have hex : ∃ q ∈ block S Q, ¬ Disjoint (q+1).primeFactors c.primeFactors := by
        by_contra! hn
        exact h ⟨hQ,hn⟩
      obtain ⟨q,hq,hn⟩ := hex
      have hv := charge_pos hn
      have hle : charge c (q+1) ≤ ∑ p ∈ block S Q, charge c (p+1) :=
        Finset.single_le_sum (f := fun p => charge c (p+1)) (fun _ _ => Nat.zero_le _) hq
      omega
    · have hv := charge_pos hQ
      omega

theorem Completion.charged_card_le (h : Completion a c C S) (I : Finset ι) (Q : ι → ℕ)
    (hQ : ∀ i ∈ I, 1 < Q i) (hdiv : (∏ i ∈ I,Q i) ∣ 2^a+1) :
    (I.filter fun i => ¬ Clean S c (Q i)).card ≤ ∑ r ∈ c.primeFactors,c.factorization r := by
  classical
  have hQ0 : ∀ i ∈ I,Q i ≠ 0 := fun i hi => by have := hQ i hi; omega
  have hP0 : (∏ i ∈ I,Q i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hQ0
  have hf (r : ℕ) : (∑ i ∈ I, (Q i).factorization r) ≤ (2^a+1).factorization r := by
    have hv := (Nat.factorization_le_iff_dvd hP0 (seed_ne_zero a)).mpr hdiv r
    rw [Nat.factorization_prod_apply hQ0] at hv
    exact hv
  have hg (r : ℕ) :
      (∑ i ∈ I, ∑ q ∈ block S (Q i), (q+1).factorization r) ≤
        ∑ q ∈ S, (q+1).factorization r := by
    rw [← Finset.sum_biUnion (h.blocks_pairwise I Q hdiv)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (block_union_subset S I Q)
      (fun _ _ _ => Nat.zero_le _)
  have hsumQ :
      (∑ i ∈ I, charge c (Q i)) =
        ∑ r ∈ c.primeFactors, ∑ i ∈ I, (Q i).factorization r := by
    unfold charge
    exact Finset.sum_comm
  have hsumS :
      (∑ i ∈ I, ∑ q ∈ block S (Q i), charge c (q+1)) =
        ∑ r ∈ c.primeFactors, ∑ i ∈ I, ∑ q ∈ block S (Q i), (q+1).factorization r := by
    unfold charge
    calc
      _ = ∑ i ∈ I, ∑ r ∈ c.primeFactors, ∑ q ∈ block S (Q i), (q+1).factorization r :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [Finset.card_filter]
  calc
    _ ≤ ∑ i ∈ I, (charge c (Q i) + ∑ q ∈ block S (Q i), charge c (q+1)) :=
      Finset.sum_le_sum fun _ _ => unit_charge_le
    _ = ∑ r ∈ c.primeFactors, ((∑ i ∈ I, (Q i).factorization r) +
      ∑ i ∈ I, ∑ q ∈ block S (Q i), (q+1).factorization r) := by
      rw [Finset.sum_add_distrib, hsumQ, hsumS, Finset.sum_add_distrib]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro r hr
      have hv := h.core_budget hr
      have h₁ := hf r
      have h₂ := hg r
      omega

end Families


theorem Completion.clean_nonempty {a c C : ℕ} {S : Finset ℕ} {Q : ℕ}
    (h : Completion a c C S) (hQodd : Odd Q) (hQgt : 1 < Q)
    (hQdvd : Q ∣ 2^a+1) (hclean : Clean S c Q) :
    (block S Q).Nonempty := by
  rcases (roots S Q).eq_empty_or_nonempty with hempty | ⟨q,hq⟩
  · have hprod := h.root_prod hQodd hQgt hQdvd hclean
    simp [hempty] at hprod
    omega
  · exact ⟨q,roots_subset Finset.inter_subset_right hq⟩

theorem abundance_ratio {S : Finset ℕ} (hS : ∀ q ∈ S, 0 < q) :
    abundance S = (∏ q ∈ S, ((q:ℚ)+1)) / ∏ q ∈ S, (q:ℚ) := by
  unfold abundance
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hS q hq).ne'
  field_simp

theorem one_lt_abundance {S : Finset ℕ} (hS : ∀ q ∈ S, 0 < q) (hne : S.Nonempty) :
    1 < abundance S := by
  have hfac : ∀ q ∈ S, (1 : ℚ) < 1 + 1/(q:ℚ) := by
    intro q hq
    have hq0 : (0:ℚ) < (q:ℚ) := by exact_mod_cast hS q hq
    have hp : 0 < 1/(q:ℚ) := by positivity
    linarith
  obtain ⟨q,hq⟩ := hne
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun p : ℕ => 1 + 1/(p:ℚ))
    (Finset.singleton_subset_iff.mpr hq) (by intro p _; positivity)
    (fun p hp _ => (hfac p hp).le)
  simp only [Finset.prod_singleton] at h
  exact (hfac q hq).trans_le h

theorem Completion.clean_abundance {a c C : ℕ} {S : Finset ℕ} {Q : ℕ}
    (h : Completion a c C S) (hQodd : Odd Q) (hQgt : 1 < Q)
    (hQdvd : Q ∣ 2^a+1) (hclean : Clean S c Q) :
    ∃ W : ℕ, abundance (block S Q) = (2^W : ℚ)/(Q:ℚ) := by
  obtain ⟨W,hw⟩ := h.clean_balance hQodd hQgt hQdvd hclean
  have hs : ∀ q ∈ block S Q, 0 < q := fun q hq =>
    (h.primes q (block_subset S Q hq)).1.pos
  have hprod : (∏ q ∈ block S Q, (q:ℚ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    exact_mod_cast (hs q hq).ne'
  have hQ0 : (Q:ℚ) ≠ 0 := by
    exact_mod_cast (show Q ≠ 0 by omega)
  refine ⟨W,?_⟩
  rw [abundance_ratio hs]
  apply (div_eq_div_iff hprod hQ0).mpr
  have hcast := congrArg (Nat.cast : ℕ → ℚ) hw
  push_cast at hcast
  rw [mul_comm (∏ q ∈ block S Q, ((q:ℚ)+1))]
  exact hcast

theorem Completion.abundance_lt_two {a c C : ℕ} {S T : Finset ℕ}
    (h : Completion a c C S) (hT : T ⊆ S) : abundance T < 2 := by
  let A : ℚ := 2^a
  let N : ℚ := ∏ q ∈ S, (q:ℚ)
  let J : ℚ := ∏ q ∈ S, ((q:ℚ)+1)
  have hA : 0 < A := pow_pos (by decide) _
  have hc : 0 < (c:ℚ) := by exact_mod_cast h.c_pos
  have hCC : (c:ℚ) ≤ (C:ℚ) := by exact_mod_cast h.core_le
  have hC : 0 < (C:ℚ) := hc.trans_le hCC
  have hN : 0 < N := Finset.prod_pos fun q hq => by exact_mod_cast (h.primes q hq).1.pos
  have hAC : 0 < (A+1)*(C:ℚ) := by positivity
  have hcast := congrArg (Nat.cast : ℕ → ℚ) h.balance
  push_cast at hcast
  rw [pow_succ] at hcast
  have hcast' : (A+1)*(C:ℚ)*J = (A*2)*(c:ℚ)*N := hcast
  have hsmall : A*(c:ℚ) < (A+1)*(C:ℚ) := by
    calc
      _ < (A+1)*(c:ℚ) := mul_lt_mul_of_pos_right (by linarith) hc
      _ ≤ _ := mul_le_mul_of_nonneg_left hCC (by positivity)
  have hbig : abundance S < 2 := by
    rw [abundance_ratio (fun q hq => (h.primes q hq).1.pos)]
    change J/N < 2
    rw [div_lt_iff₀ hN]
    apply (mul_lt_mul_iff_of_pos_left hAC).mp
    rw [hcast']
    have h₂ : (A*2)*(c:ℚ) < (A+1)*(C:ℚ)*2 := by nlinarith only [hsmall]
    simpa only [mul_assoc] using mul_lt_mul_of_pos_right h₂ hN
  have hfac : ∀ q ∈ S, (1:ℚ) ≤ 1 + 1/(q:ℚ) := by
    intro q hq
    have hq0 : 0 < (q:ℚ) := by exact_mod_cast (h.primes q hq).1.pos
    have hd : 0 ≤ 1/(q:ℚ) := by positivity
    linarith
  exact (Finset.prod_le_prod_of_subset_of_one_le hT (fun q hq => by linarith [hfac q (hT hq)])
    (fun q hq _ => hfac q hq)).trans_lt hbig

theorem Completion.blocks_abundance_lt_two {ι : Type*} [DecidableEq ι]
    {a c C : ℕ} {S : Finset ℕ} (h : Completion a c C S) (I : Finset ι) (Q : ι → ℕ)
    (hdiv : (∏ i ∈ I,Q i) ∣ 2^a+1) :
    (∏ i ∈ I, abundance (block S (Q i))) < 2 := by
  unfold abundance
  rw [← Finset.prod_biUnion (h.blocks_pairwise I Q hdiv)]
  exact h.abundance_lt_two (block_union_subset S I Q)

end E1052CoreForest


open scoped BigOperators

namespace E1052FixedLayers

/- The quotient congruence adapts the checked public argument in the merged
Erdos1052.R1.H2.R1.H1.R1 reduction. The layer families below are new. -/
theorem odd_pow_add_one_int (z : ℤ) (k : ℕ) :
    (z + 1) ^ 2 ∣ z ^ (2 * k + 1) + 1 - (2 * (k : ℤ) + 1) * (z + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨z ^ 2 * c + ((2 * (k : ℤ) + 1) * (z - 1) - 1), ?_⟩
    push_cast
    linear_combination z ^ 2 * hc

theorem exists_quot_mod {z e : ℕ} (he : Odd e) :
    ∃ Q : ℕ, 1 + z ^ e = (z + 1) * Q ∧ Q % (z + 1) = e % (z + 1) := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨Q, hQ⟩ := Odd.nat_add_dvd_pow_add_pow z 1 (n := 2 * k + 1) ⟨k, rfl⟩
  rw [one_pow] at hQ
  refine ⟨Q, by linarith, ?_⟩
  obtain ⟨c, hc⟩ := odd_pow_add_one_int (z : ℤ) k
  have hQ' : ((z : ℤ)) ^ (2 * k + 1) + 1 = ((z : ℤ) + 1) * Q := by exact_mod_cast hQ
  have hz1 : ((z : ℤ) + 1) ≠ 0 := by positivity
  have h2 : (Q : ℤ) - (2 * (k : ℤ) + 1) = ((z : ℤ) + 1) * c := by
    apply mul_left_cancel₀ hz1
    linear_combination hc - hQ'
  have h3 : (Q : ℤ) ≡ ((2 * k + 1 : ℕ) : ℤ) [ZMOD ((z + 1 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-c, by push_cast; linarith⟩
  exact Int.natCast_modEq_iff.mp h3

def layer (s p r : ℕ) : ℕ :=
  (2 ^ (p * (2 ^ s * p ^ r)) + 1) / (2 ^ (2 ^ s * p ^ r) + 1)

theorem layer_eq (s p r : ℕ) (hp : Odd p) :
    2 ^ (p * (2 ^ s * p ^ r)) + 1 =
      (2 ^ (2 ^ s * p ^ r) + 1) * layer s p r := by
  obtain ⟨Q, hQ, _⟩ := exists_quot_mod (z := 2 ^ (2 ^ s * p ^ r)) hp
  have h : 2 ^ (p * (2 ^ s * p ^ r)) + 1 =
      (2 ^ (2 ^ s * p ^ r) + 1) * Q := by
    rw [mul_comm p _, pow_mul, add_comm]
    exact hQ
  dsimp [layer]
  exact (Nat.mul_div_cancel' (h ▸ dvd_mul_right _ _)).symm

theorem layer_congr (s p r : ℕ) (hp : Odd p) :
    layer s p r % (2 ^ (2 ^ s * p ^ r) + 1) =
      p % (2 ^ (2 ^ s * p ^ r) + 1) := by
  obtain ⟨Q, hQ, hc⟩ := exists_quot_mod (z := 2 ^ (2 ^ s * p ^ r)) hp
  have h : 2 ^ (p * (2 ^ s * p ^ r)) + 1 =
      (2 ^ (2 ^ s * p ^ r) + 1) * Q := by
    rw [mul_comm p _, pow_mul, add_comm]
    exact hQ
  have he : layer s p r = Q := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (2 ^ s * p ^ r) + 1)
    exact (layer_eq s p r hp).symm.trans h
  simpa only [he] using hc

theorem layer_gt_one (s p r : ℕ) (hp : 1 < p) (hodd : Odd p) :
    1 < layer s p r := by
  have ht : 0 < 2 ^ s * p ^ r := Nat.mul_pos (by positivity) (pow_pos (by omega) _)
  have hz : 1 < 2 ^ (2 ^ s * p ^ r) := Nat.one_lt_two_pow ht.ne'
  have hg : 2 ^ (2 ^ s * p ^ r) < 2 ^ (p * (2 ^ s * p ^ r)) := by
    have hpow : (2 ^ (2 ^ s * p ^ r)) ^ p = 2 ^ (p * (2 ^ s * p ^ r)) := by
      rw [← pow_mul, mul_comm (2 ^ s * p ^ r) p]
    rw [← hpow]
    simpa only [pow_one] using Nat.pow_lt_pow_right hz hp
  by_contra! h
  have hle := Nat.mul_le_mul_left (2 ^ (2 ^ s * p ^ r) + 1) h
  rw [← layer_eq s p r hodd, mul_one] at hle
  omega

theorem layer_odd (s p r : ℕ) (hp : 1 < p) (hodd : Odd p) :
    Odd (layer s p r) := by
  have ht : p * (2 ^ s * p ^ r) ≠ 0 := by positivity
  have h := (even_two : Even (2 : ℕ)).pow_of_ne_zero ht
  have ho := h.add_one
  rw [layer_eq s p r hodd] at ho
  exact (Nat.odd_mul.mp ho).2

theorem layer_product (s p e : ℕ) (hp : Odd p) :
    (2 ^ (2 ^ s) + 1) * (∏ r ∈ Finset.range e, layer s p r) =
      2 ^ (2 ^ s * p ^ e) + 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, ← layer_eq s p e hp]
    congr 2
    rw [pow_succ]
    ring

theorem layer_product_dvd {m : ℕ} (hm : Odd m) (s p e : ℕ) (hp : Odd p)
    (hd : p ^ e ∣ m) :
    (∏ r ∈ Finset.range e, layer s p r) ∣ 2 ^ (2 ^ s * m) + 1 := by
  have hbase : (∏ r ∈ Finset.range e, layer s p r) ∣ 2 ^ (2 ^ s * p ^ e) + 1 := by
    rw [← layer_product s p e hp]
    exact dvd_mul_left _ _
  obtain ⟨k, rfl⟩ := hd
  have hk : Odd k := (Nat.odd_mul.mp hm).2
  have h := hk.nat_add_dvd_pow_add_pow (2 ^ (2 ^ s * p ^ e)) 1
  rw [one_pow, ← pow_mul, mul_assoc] at h
  exact hbase.trans h

theorem first_layer_coprime (s : ℕ) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q) (hne : p ≠ q) :
    Nat.Coprime (layer s p 0) (layer s q 0) := by
  apply Nat.coprime_of_dvd'
  intro r hr hrd hrd'
  let _ : Fact r.Prime := ⟨hr⟩
  let z : ZMod r := (2 : ZMod r) ^ (2 ^ s)
  have pow_one {v : ℕ} (hvo : Odd v) (hv : r ∣ layer s v 0) : (-z) ^ v = 1 := by
    have hb : r ∣ 2 ^ (v * (2 ^ s)) + 1 := by
      have h := layer_eq s v 0 hvo
      simp only [pow_zero, mul_one] at h
      rw [h]
      exact dvd_mul_of_dvd_right hv _
    have hzero := (ZMod.natCast_eq_zero_iff _ r).mpr hb
    push_cast at hzero
    rw [hvo.neg_pow]
    dsimp [z]
    rw [← pow_mul, mul_comm (2 ^ s) v]
    linear_combination -hzero
  have horder : orderOf (-z) = 1 :=
    Nat.eq_one_of_dvd_coprimes ((Nat.coprime_primes hp hq).mpr hne)
      (orderOf_dvd_of_pow_eq_one (pow_one hpo hrd))
      (orderOf_dvd_of_pow_eq_one (pow_one hqo hrd'))
  have hz : z + 1 = 0 := by
    have h := orderOf_eq_one_iff.mp horder
    linear_combination -h
  have hd : r ∣ 2 ^ (2 ^ s) + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    push_cast
    exact hz
  have hdiv {v : ℕ} (hvo : Odd v) (hv : r ∣ layer s v 0) : r ∣ v := by
    have hcon := layer_congr s v 0 hvo
    simp only [pow_zero, mul_one] at hcon
    have hh : layer s v 0 % r = v % r := Nat.ModEq.of_dvd hd hcon
    exact Nat.dvd_of_mod_eq_zero (hh.symm.trans (Nat.mod_eq_zero_of_dvd hv))
  have hrp := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hdiv hpo hrd)
  have hrq := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hdiv hqo hrd')
  exact False.elim (hne (hrp.symm.trans hrq))

theorem prod_dvd_of_pairwise {I : Finset ℕ} {Q : ℕ → ℕ} {F : ℕ}
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Nat.Coprime (Q i) (Q j))
    (hd : ∀ i ∈ I, Q i ∣ F) : (∏ i ∈ I, Q i) ∣ F := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi]
    have hcp : Nat.Coprime (Q i) (∏ j ∈ I, Q j) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      exact hpair i (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj)
        (ne_of_mem_of_not_mem hj hi).symm
    apply hcp.mul_dvd_of_dvd_of_dvd (hd i (Finset.mem_insert_self ..))
    apply ih
    · intro j hj k hk hne
      exact hpair j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hne
    · intro j hj
      exact hd j (Finset.mem_insert_of_mem hj)

theorem first_layer_product_dvd {m : ℕ} (hm : Odd m) (s : ℕ) :
    (∏ p ∈ m.primeFactors, layer s p 0) ∣ 2 ^ (2 ^ s * m) + 1 := by
  apply prod_dvd_of_pairwise
  · intro p hp q hq hne
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hpo : Odd p := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hqo : Odd q := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
    exact first_layer_coprime s hpp hqp hpo hqo hne
  · intro p hp
    have hpo : Odd p := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    simpa using layer_product_dvd hm s p 1 hpo
      (by simpa using Nat.dvd_of_mem_primeFactors hp)

end E1052FixedLayers


open scoped BigOperators

namespace E1052FixedLayers

theorem normalize_dyadic {p t Q W : ℕ} {A : ℚ}
    (hp : 3 ≤ p) (ht : 0 < t)
    (hQ : 2^(p*t)+1 = (2^t+1)*Q)
    (hA1 : 1 < A) (hA2 : A < 2) (hW : (Q : ℚ)*A = 2^W) :
    let Y := (2 : ℚ)^t
    let H := (2 : ℚ)^((p-1)*t)
    A*(Y*H+1)=H*(Y+1) := by
  let D := (p-1)*t
  have hD : t + D = p*t := by
    calc t + D = (1+(p-1))*t := by rw [Nat.add_mul]; simp [D]
         _ = p*t := by congr 1; omega
  have hY : 2 ≤ (2 : ℚ)^t := by
    have h := pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num) (show 1 ≤ t by omega)
    simpa using h
  have htD : 1 ≤ D := Nat.mul_pos (by omega) ht
  have hH : 2 ≤ (2 : ℚ)^D := by
    simpa using pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num) htD
  have hrel : (2:ℚ)^t*2^D+1 = (2^t+1)*Q := by
    rw [← pow_add, hD]
    exact_mod_cast hQ
  have qpos : (0:ℚ) < Q := by
    have h : Q ≠ 0 := by rintro rfl; simp at hQ
    exact_mod_cast Nat.pos_of_ne_zero h
  have hqlo : (2:ℚ)^D < 2*Q := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ (2:ℚ)^D-2*Q by linarith)
      (show 0 ≤ (2:ℚ)^t+1 by linarith),
      mul_nonneg (show 0 ≤ (2:ℚ)^t-1 by linarith)
        (show 0 ≤ (2:ℚ)^D by positivity)]
  have hqhi : (Q:ℚ) < 2^D := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (2:ℚ)^t+1 by linarith)]
  have hlow : (Q:ℚ) < 2^W := by nlinarith [mul_pos qpos (sub_pos.mpr hA1)]
  have hhigh : (2:ℚ)^W < 2*Q := by nlinarith [mul_pos qpos (sub_pos.mpr hA2)]
  have hwd : W = D := by
    rcases lt_trichotomy W D with h | h | h
    · have hh := pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num)
          (show W+1 ≤ D by omega)
      rw [pow_succ] at hh
      linarith
    · exact h
    · have hh := pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num)
          (show D+1 ≤ W by omega)
      rw [pow_succ] at hh
      linarith
  change A*((2:ℚ)^t*2^D+1)=2^D*(2^t+1)
  calc
    _ = ((Q:ℚ)*A)*(2^t+1) := by rw [hrel]; ring
    _ = _ := by rw [hW, hwd]

theorem normalize_abundance {p t Q W : ℕ} {A : ℚ}
    (hp : 3 ≤ p) (ht : 0 < t)
    (hQ : 2^(p*t)+1 = (2^t+1)*Q)
    (hA1 : 1 < A) (hA2 : A < 2) (hW : (Q : ℚ)*A = 2^W) :
    A = (1+1/(2:ℚ)^t)/(1+(1/(2:ℚ)^t)^p) := by
  have h := normalize_dyadic hp ht hQ hA1 hA2 hW
  dsimp only at h
  let Y := (2:ℚ)^t
  let H := (2:ℚ)^((p-1)*t)
  have hY : Y ≠ 0 := by positivity
  have hH : H ≠ 0 := by positivity
  have hpos : 0 < Y*H+1 := by positivity
  have hexp : t+(p-1)*t = p*t := by
    calc
      _ = (1+(p-1))*t := by ring
      _ = p*t := by congr 1; omega
  have hpow : Y^p = Y*H := by
    dsimp [Y,H]
    rw [← pow_mul, ← pow_add, hexp, Nat.mul_comm t p]
  calc
    A = H*(Y+1)/(Y*H+1) := (eq_div_iff (ne_of_gt hpos)).mpr h
    _ = (1+1/Y)/(1+(1/Y)^p) := by
      rw [one_div_pow, hpow]
      field_simp
    _ = _ := rfl

end E1052FixedLayers


open scoped BigOperators
namespace E1052FixedCore.NearMersenne

/-- Total reciprocal weight is bounded by the budgets of terminal vertices. -/
theorem flow_sum (T : Finset ℕ) (g : ℕ → ℕ) (w : ℕ → ℚ)
    (hw : ∀ q ∈ T, 1 / (q : ℚ) ≤ w q)
    (hstep : ∀ q ∈ T, g q ∈ T → w q ≤ w (g q) - 1 / (g q : ℚ))
    (hinj : ∀ q ∈ T, ∀ r ∈ T, g q ∈ T → g q = g r → q = r) :
    ∑ q ∈ T, 1 / (q : ℚ) ≤ ∑ q ∈ T.filter (fun q => g q ∉ T), w q := by
  classical
  let U := T.filter (fun q => g q ∈ T)
  have hsub : U.image g ⊆ T := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hq).2
  have hU : ∑ q ∈ U, w q ≤ ∑ q ∈ T, (w q - 1/(q:ℚ)) := by
    calc ∑ q ∈ U, w q ≤ ∑ q ∈ U, (w (g q) - 1/(g q : ℚ)) :=
            Finset.sum_le_sum fun q hq => hstep q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
         _ = ∑ q ∈ U.image g, (w q - 1/(q:ℚ)) := by
            symm
            apply Finset.sum_image
            intro q hq r hr he
            exact hinj q (Finset.mem_filter.mp hq).1 r (Finset.mem_filter.mp hr).1
              (Finset.mem_filter.mp hq).2 he
         _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ => sub_nonneg.mpr (hw q hq))
  rw [Finset.sum_sub_distrib] at hU
  have hsplit := Finset.sum_filter_add_sum_filter_not T (fun q => g q ∈ T) w
  change (∑ q ∈ U, w q) + _ = _ at hsplit
  linarith

/-- A finite product is at most the geometric majorant for its reciprocal sum. -/
theorem product_majorant (T : Finset ℕ) (h : (∑ q ∈ T, 1/(q:ℚ)) < 1) :
    (∏ q ∈ T, (1+1/(q:ℚ))) * (1-∑ q ∈ T, 1/(q:ℚ)) ≤ 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert v T hv ih =>
    rw [Finset.sum_insert hv] at h
    rw [Finset.prod_insert hv,Finset.sum_insert hv]
    have h0 : (0:ℚ) ≤ 1/v := by positivity
    have hs : (0:ℚ) ≤ ∑ q ∈ T, 1/(q:ℚ) := Finset.sum_nonneg (fun _ _ => by positivity)
    have hp : (0:ℚ) ≤ ∏ q ∈ T, (1+1/(q:ℚ)) := Finset.prod_nonneg (fun _ _ => by positivity)
    have h' := ih (by linarith)
    calc
       _ = (∏ q ∈ T, (1+1/(q:ℚ))) *
          ((1+1/(v:ℚ))*(1-(1/v + ∑ q ∈ T, 1/(q:ℚ)))) := by ring
       _ ≤ (∏ q ∈ T, (1+1/(q:ℚ)))*(1-∑ q ∈ T, 1/(q:ℚ)) := by
          apply mul_le_mul_of_nonneg_left _ hp
          nlinarith [mul_nonneg h0 hs, sq_nonneg (1/(v:ℚ))]
       _ ≤ 1 := h'

theorem gap_of_mass {T : Finset ℕ} {p : ℕ} {x : ℚ} (hp : 3 ≤ p) (hx : 0 < x)
    (hxsmall : x ≤ 1/256) (hA : (∏ q ∈ T, (1+1/(q:ℚ))) = (1+x)/(1+x^p))
    (hmass : (∑ q ∈ T, 1/(q:ℚ)) ≤ (95/96)*x/(1-x)) : False := by
  have hpos : 0 < 1-x := by linarith
  have hs0 := (le_div_iff₀ hpos).mp hmass
  have hs1 : (∑ q ∈ T, 1/(q:ℚ)) < 1 := by
    by_contra! hh
    nlinarith [mul_le_mul_of_nonneg_right hh hpos.le]
  have H := product_majorant T hs1
  rw [hA,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at H
  have hpow : x^p ≤ x^3 := pow_le_pow_of_le_one hx.le (by linarith) hp
  have hh2 : x^2 ≤ (1/256)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxsmall) (show 0 ≤ 1/256+x by linarith)]
  have hp3 : x^3 ≤ (1/256)^2*x := by
    nlinarith [mul_le_mul_of_nonneg_right hh2 hx.le]
  have hx2 := mul_le_mul_of_nonneg_right hxsmall hx.le
  have hsa := mul_le_mul_of_nonneg_right hs0 (show 0 ≤ 1+x by linarith)
  have hprod := mul_le_mul_of_nonneg_right H hpos.le
  nlinarith [mul_nonneg (pow_nonneg hx.le p) hx.le]

end E1052FixedCore.NearMersenne

open scoped BigOperators
namespace E1052FixedCore.NearMersenne

def coeff (B D : Finset ℕ) (q : ℕ) : ℚ :=
  if q∈B then 3/2 else if q∈D then 7/4 else 2

theorem coeff_bounds (B D : Finset ℕ) (q : ℕ) : 1 ≤ coeff B D q ∧ coeff B D q ≤ 2 := by
  by_cases hb : q∈B <;> by_cases hd : q∈D <;> norm_num [coeff,hb,hd]

theorem coeff_B {B D : Finset ℕ} {q : ℕ} (hq : q ∈ B) : coeff B D q = 3/2 := by
  simp [coeff,hq]

theorem coeff_D {B D : Finset ℕ} {q : ℕ} (hq : q ∈ D) : coeff B D q ≤ 7/4 := by
  simp only [coeff,if_pos hq]
  split <;> norm_num

theorem edge_ratio {q c : ℕ} (hq : q.Prime) (hq2 : q≠2) (hc : c.Prime) (hc2 : c≠2)
    (hd : c ∣ q+1) : ∃ m : ℕ, 2 ≤ m ∧ (m=2 ∨ 4 ≤ m) ∧ q+1=m*c := by
  obtain ⟨m,hm⟩ := hd
  have h1 : (q+1)%2=0 := by have := Nat.odd_iff.mp (hq.odd_of_ne_two hq2); omega
  rw [hm,Nat.mul_mod,Nat.odd_iff.mp (hc.odd_of_ne_two hc2)] at h1
  simp only [Nat.one_mul,Nat.mod_mod] at h1
  have hp : m≠0 := by rintro rfl; simp at hm
  exact ⟨m,by omega,by omega,by simpa [Nat.mul_comm] using hm⟩

theorem weight_step (B D : Finset ℕ) {q c : ℕ} (hq : q.Prime) (hq2 : q≠2)
    (hc : c.Prime) (hc2 : c≠2) (hd : c ∣ q+1)
    (hB : c∈B → q+1≠2*c) (hD : c∈D → q+1=2*c → q∈B) :
    coeff B D q / ((q:ℚ)-1) ≤ coeff B D c / ((c:ℚ)-1) - 1/(c:ℚ) := by
  obtain ⟨m,hm,hm',he⟩ := edge_ratio hq hq2 hc hc2 hd
  have hn : 1+coeff B D q/(m:ℚ) ≤ coeff B D c := by
    have hm1 : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
    rw [← le_sub_iff_add_le', div_le_iff₀ hm1]
    have hbound := (coeff_bounds B D q).2
    by_cases hb : c∈B
    · rw [coeff_B hb]
      have h4 : 4 ≤ m := by
        rcases hm' with h | h
        · exact False.elim (hB hb (h ▸ he))
        · exact h
      have h4' : (4:ℚ) ≤ m := by exact_mod_cast h4
      linarith
    · by_cases hcd : c∈D
      · simp only [coeff,if_neg hb,if_pos hcd]
        rcases hm' with hm2|hm4
        · have hqb := hD hcd (hm2 ▸ he)
          norm_num [hqb,hm2]
        · have hm4' : (4:ℚ) ≤ m := by exact_mod_cast hm4
          change coeff B D q ≤ (7/4-1)*(m:ℚ)
          linarith
      · simp only [coeff,if_neg hb,if_neg hcd]
        change coeff B D q ≤ (2-1)*(m:ℚ)
        have hm' : (2:ℚ) ≤ m := by exact_mod_cast hm
        linarith
  have c2 : (2:ℚ) ≤ c := by exact_mod_cast hc.two_le
  have q2 : (2:ℚ) ≤ q := by exact_mod_cast hq.two_le
  have m2 : (2:ℚ) ≤ m := by exact_mod_cast hm
  have he' : (q:ℚ)+1 = (m:ℚ)*c := by exact_mod_cast he
  have hden : (m:ℚ)*((c:ℚ)-1) ≤ (q:ℚ)-1 := by nlinarith
  have hnon := (coeff_bounds B D q).1
  have h1 : 1/(c:ℚ) ≤ 1/((c:ℚ)-1) := by
    apply one_div_le_one_div_of_le (by linarith); linarith
  have h2 : coeff B D q/((q:ℚ)-1) ≤ (coeff B D q/(m:ℚ))/((c:ℚ)-1) := by
    rw [div_div]
    exact div_le_div_of_nonneg_left (by linarith) (mul_pos (by linarith) (by linarith)) hden
  have h3 := div_le_div_of_nonneg_right hn (show 0 ≤ (c:ℚ)-1 by linarith)
  rw [add_div] at h3
  linarith

theorem profile_leaves (T B D : Finset ℕ)
    (hT : ∀ q∈T, q.Prime ∧ q≠2)
    (hcl : ∀ q∈T, ∀ c, c.Prime → c≠2 → c∣q+1 → c∈T)
    (huni : ∀ c∈T, ∀ q∈T, ∀ r∈T, c∣q+1 → c∣r+1 → q=r)
    (hB : ∀ q∈T, ∀ c∈B, q+1≠2*c) (hD : ∀ q∈T, ∀ c∈D, q+1=2*c → q∈B) :
    ∃ L⊆T, (∀ q∈L, ∃ k : ℕ, q+1=2^k) ∧
      (∑ q∈T, 1/(q:ℚ)) ≤ ∑ q∈L, coeff B D q/((q:ℚ)-1) := by
  classical
  let child (q : ℕ) := ∃ c : ℕ, c.Prime ∧ c≠2 ∧ c∣q+1
  let g (q : ℕ) := if h : child q then h.choose else 1
  have gspec (q : ℕ) (h : child q) : (g q).Prime ∧ g q≠2 ∧ g q∣q+1 := by
    simpa [g,h] using h.choose_spec
  have gdvd (q : ℕ) : g q ∣ q+1 := by
    by_cases h : child q
    · exact (gspec q h).2.2
    · simp [g,h]
  let L := T.filter (fun q => g q ∉ T)
  refine ⟨L,Finset.filter_subset _ _,?_,?_⟩
  · intro q hq
    obtain ⟨hqT,hn⟩ := Finset.mem_filter.mp hq
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (q+1) with H|⟨c,hc,hd,ho⟩
    · exact H
    · have h2 : c≠2 := by rintro rfl; exact absurd ho (by decide)
      have H := gspec q ⟨c,hc,h2,hd⟩
      exact False.elim (hn (hcl q hqT _ H.1 H.2.1 H.2.2))
  · apply flow_sum T g
    · intro q hq
      have h2 : (2:ℚ) ≤ q := by exact_mod_cast (hT q hq).1.two_le
      have h := (coeff_bounds B D q).1
      calc 1/(q:ℚ) ≤ 1/((q:ℚ)-1) := one_div_le_one_div_of_le (by linarith) (by linarith)
           _ ≤ _ := div_le_div_of_nonneg_right h (by linarith)
    · intro q hq hc
      exact weight_step B D (hT _ hq).1 (hT _ hq).2 (hT _ hc).1 (hT _ hc).2
        (gdvd q) (hB q hq _) (hD q hq _)
    · intro q hq r hr hc he
      exact huni _ hc _ hq _ hr (gdvd q) (he ▸ (gdvd r))

end E1052FixedCore.NearMersenne
open scoped BigOperators
namespace E1052FixedCore.NearMersenne

theorem mem_mersenne {q k : ℕ} (h : q+1=2^k) : q=mersenne k := by
  unfold mersenne
  omega

theorem no_double_m1 {q t : ℕ} (hq : q.Prime) (ht : 8≤t) (hm : t%10=6) :
    q+1 ≠ 2*mersenne (t+1) := by
  intro he
  have hone : 1 ≤ (2:ℕ)^(t+1) := Nat.one_le_two_pow
  have he' : q+3=2^(t+2) := by
    change q+1=2*(2^(t+1)-1) at he
    rw [show t+2=(t+1)+1 by omega,pow_succ]
    omega
  have hp10 : (2:ℕ)^(10*(t/10)) ≡ 1 [MOD 11] := by
    simpa [pow_mul] using (show (2:ℕ)^10 ≡ 1 [MOD 11] by decide).pow (t/10)
  have hmod : (2:ℕ)^(t+2) ≡ 3 [MOD 11] := by
    rw [show t+2=10*(t/10)+8 by omega,pow_add]
    simpa using hp10.mul (show (2:ℕ)^8 ≡ 3 [MOD 11] by decide)
  change (2:ℕ)^(t+2)%11=3%11 at hmod
  have hd : 11 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hl : 2^10 ≤ (2:ℕ)^(t+2) := Nat.pow_le_pow_right (by decide) (by omega)
  rcases hq.eq_one_or_self_of_dvd _ hd with hh|hh <;> omega

theorem no_second_m3 {q t : ℕ} (hq : q.Prime) (ht : 8≤t) (hm : t%4=0) :
    q+1 ≠ 2*(2*mersenne (t+3)-1) := by
  intro he
  have hone : 1 ≤ (2:ℕ)^(t+3) := Nat.one_le_two_pow
  have he' : q+7=2^(t+5) := by
    change q+1=2*(2*(2^(t+3)-1)-1) at he
    rw [show t+5=(t+3)+2 by omega,pow_add]
    norm_num
    have hh : 2 ≤ (2:ℕ)^(t+3) := by
      simpa using (Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ t+3 by omega))
    omega
  have hp4 : (2:ℕ)^(4*(t/4)) ≡ 1 [MOD 5] := by
    simpa [pow_mul] using (show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow (t/4)
  have hmod : (2:ℕ)^(t+5) ≡ 2 [MOD 5] := by
    rw [show t+5=4*(t/4)+5 by omega,pow_add]
    simpa using hp4.mul (show (2:ℕ)^5 ≡ 2 [MOD 5] by decide)
  change (2:ℕ)^(t+5)%5=2%5 at hmod
  have hd : 5 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hl : 2^13 ≤ (2:ℕ)^(t+5) := Nat.pow_le_pow_right (by decide) (by omega)
  rcases hq.eq_one_or_self_of_dvd _ hd with hh|hh <;> omega

theorem leaf_exponents {p t : ℕ} {T L : Finset ℕ} (ht : 8 ≤ t)
    (hT : ∀ q∈T, q.Prime ∧ q≠2) (hLT : L⊆T) (hL : ∀ q∈L, ∃ k : ℕ, q+1=2^k)
    (hA : (∏ q∈T,(1+1/(q:ℚ))) = (1+(1/(2:ℚ)^t))/(1+(1/(2:ℚ)^t)^p)) :
    ∀ q∈L, ∃ k : ℕ, q+1=2^k ∧ t<k ∧ k.Prime ∧ k%2=1 := by
  intro q hq
  obtain ⟨k,hk⟩ := hL q hq
  have hqT := hLT hq
  have hqpos : (0:ℚ) < q := by exact_mod_cast (hT _ hqT).1.pos
  have hxp : (0:ℚ) < (1/(2:ℚ)^t)^p := by positivity
  have hprod := Finset.prod_le_prod_of_subset_of_one_le (f:=fun r : ℕ => 1+1/(r:ℚ))
    (Finset.singleton_subset_iff.mpr hqT) (fun i _ => by positivity) (fun i _ _ => by
      have : (0:ℚ) ≤ 1/i := by positivity
      linarith)
  have hlt : 1+1/(q:ℚ) < 1+1/(2:ℚ)^t := by
    apply lt_of_le_of_lt (by simpa using hprod : 1+1/(q:ℚ) ≤ ∏ r∈T,(1+1/(r:ℚ)))
    rw [hA,div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hxp (show 0<1/(2:ℚ)^t by positivity)]
  have hkt : t<k := by
    by_contra! h
    have hqle : q≤(2:ℕ)^t := by have := Nat.pow_le_pow_right (by decide : 0<2) h; omega
    have hqle' : (q:ℚ) ≤ (2:ℚ)^t := by exact_mod_cast hqle
    have := one_div_le_one_div_of_le hqpos hqle'
    linarith
  have hkp : k.Prime := Nat.Prime.of_mersenne ((mem_mersenne hk) ▸ (hT q hqT).1)
  exact ⟨k,hk,hkt,hkp,Nat.odd_iff.mp (hkp.odd_of_ne_two (by omega))⟩

end E1052FixedCore.NearMersenne

namespace E1052FixedCore.NearMersenne

open scoped BigOperators

/-- A single Mersenne reciprocal is bounded by its normalized exponent weight. -/
theorem single_reciprocal {q t h : ℕ} (ht : 1 ≤ t) (hh : 1 ≤ h)
    (hq : q+1 = 2^(t+h)) :
    1/((q:ℚ)-1) ≤ 1/((2:ℚ)^h*((2:ℚ)^t-1)) := by
  have ht' : 0 < (2:ℚ)^t-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have htwo : (2:ℚ) ≤ (2:ℚ)^h := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num) hh
  have hcast : (q:ℚ)+1 = (2:ℚ)^(t+h) := by exact_mod_cast hq
  rw [pow_add] at hcast
  apply one_div_le_one_div_of_le (mul_pos (by positivity) ht')
  nlinarith only [hcast, htwo]

private theorem geom_quarter (n : ℕ) :
    (∑ j ∈ Finset.range n, (1/4:ℚ)^j) = (4/3:ℚ)*(1-(1/4:ℚ)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- The combined weight of distinct Mersenne exponents with spacing two. -/
theorem spaced_reciprocal (t h : ℕ) (L : Finset ℕ) (ht : 1 ≤ t) (hh : 1 ≤ h)
    (hL : ∀ q ∈ L, ∃ j : ℕ, q+1 = 2^(t+h+2*j)) :
    (∑ q ∈ L, 1/((q:ℚ)-1)) ≤ (4/3)/((2:ℚ)^h*((2:ℚ)^t-1)) := by
  classical
  let D := (2:ℚ)^h*((2:ℚ)^t-1)
  have ht' : 0 < (2:ℚ)^t-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have hD : 0 < D := mul_pos (by positivity) ht'
  let idx (q : ℕ) := if hq : q ∈ L then (hL q hq).choose else 0
  have hidx (q : ℕ) (hq : q ∈ L) : q+1 = 2^(t+h+2*idx q) := by
    simpa only [idx, dif_pos hq] using (hL q hq).choose_spec
  have hinj : Set.InjOn idx (L : Set ℕ) := by
    intro q hq q' hq' he
    have hq₁ := hidx q hq
    have hq₂ := hidx q' hq'
    rw [he] at hq₁
    omega
  let J := L.image idx
  let N := J.sup id + 1
  have hJ : J ⊆ Finset.range N := by
    intro j hj
    have hj' : j ≤ J.sup id := Finset.le_sup (f := id) hj
    exact Finset.mem_range.mpr (by omega)
  have hs : (∑ j ∈ J, (1/4:ℚ)^j) ≤ 4/3 := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, (1/4:ℚ)^j :=
        Finset.sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => by positivity)
      _ = (4/3:ℚ)*(1-(1/4:ℚ)^N) := geom_quarter N
      _ ≤ 4/3 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (sub_le_self (1:ℚ) (show (0:ℚ) ≤ (1/4:ℚ)^N by positivity)) (by norm_num : (0:ℚ) ≤ 4/3)
  have hs₁ : (∑ q ∈ L, (1/4:ℚ)^(idx q)) = ∑ j ∈ J, (1/4:ℚ)^j :=
    (Finset.sum_image hinj).symm
  calc
    (∑ q ∈ L, 1/((q:ℚ)-1)) ≤ ∑ q ∈ L, (1/4:ℚ)^(idx q)/D := by
      apply Finset.sum_le_sum
      intro q hq
      calc
        _ ≤ 1/((2:ℚ)^(h+2*idx q)*((2:ℚ)^t-1)) :=
          single_reciprocal ht (by omega) (by simpa only [Nat.add_assoc] using hidx q hq)
        _ = _ := by
          dsimp only [D]
          simp only [pow_add, pow_mul, div_pow, one_pow]
          norm_num
          field_simp [ht'.ne']
    _ = (∑ q ∈ L, (1/4:ℚ)^(idx q))/D := (Finset.sum_div _ _ _).symm
    _ ≤ (4/3)/D := div_le_div_of_nonneg_right (hs₁.trans_le hs) hD.le

end E1052FixedCore.NearMersenne

open scoped BigOperators
namespace E1052FixedCore.NearMersenne

private theorem peel (L : Finset ℕ) (w : ℕ→ℚ) (a : ℕ) (hw : 0≤w a) :
    ∑ q∈L, w q ≤ w a + ∑ q∈L.erase a, w q := by
  classical
  by_cases ha : a∈L
  · exact le_of_eq (Finset.add_sum_erase L w ha).symm
  · rw [Finset.erase_eq_of_notMem ha]
    linarith

theorem impossible {p t : ℕ} (T : Finset ℕ) (hp : 3≤p) (ht : 8≤t)
    (hT : ∀ q∈T, q.Prime ∧ q≠2)
    (hcl : ∀ q∈T, ∀ c, c.Prime → c≠2 → c∣q+1 → c∈T)
    (huni : ∀ c∈T, ∀ q∈T, ∀ r∈T, c∣q+1 → c∣r+1 → q=r)
    (hA : (∏ q∈T,(1+1/(q:ℚ))) = (1+(1/(2:ℚ)^t))/(1+(1/(2:ℚ)^t)^p))
    (hcase : Odd t ∨ (Even t ∧ mersenne (t+1) ∉ T) ∨
      (t%10=6 ∧ t%3=0) ∨ t%60=16) : False := by
  classical
  let a := mersenne (t+1)
  let b := mersenne (t+3)
  let B : Finset ℕ := (if t%10=6 then {a} else ∅) ∪ (if t%4=0 then {2*b-1} else ∅)
  let D : Finset ℕ := if t%4=0 then {b} else ∅
  have hB : ∀ q∈T, ∀ c∈B, q+1≠2*c := by
    intro q hq c hc
    rcases Finset.mem_union.mp hc with hm|hm
    · split at hm
      next hk => obtain rfl := Finset.mem_singleton.mp hm; exact no_double_m1 (hT _ hq).1 ht hk
      next => simp at hm
    · split at hm
      next hk => obtain rfl := Finset.mem_singleton.mp hm; exact no_second_m3 (hT _ hq).1 ht hk
      next => simp at hm
  have hD : ∀ q∈T, ∀ c∈D, q+1=2*c → q∈B := by
    intro q hq c hc he
    change c∈(if t%4=0 then {b} else (∅:Finset ℕ)) at hc
    split at hc
    next h =>
      obtain rfl := Finset.mem_singleton.mp hc
      have eq : q=2*b-1 := by omega
      simp [B,h,eq]
    next => simp at hc
  obtain ⟨L,hLT,hL,hSum⟩ := profile_leaves T B D hT hcl huni hB hD
  have good := leaf_exponents ht hT hLT hL hA
  let Y := (2:ℚ)^t-1
  have htq : (256:ℚ)≤2^t := by
    calc (256:ℚ)=2^8 := by norm_num
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) ht
  have hY : 0<Y := by dsimp [Y]; linarith
  let w (q : ℕ) := coeff B D q/((q:ℚ)-1)
  have tail (K : Finset ℕ) (d : ℕ) (hd : 1≤d) (hKT : K⊆T)
      (hK : ∀ q∈K, ∃ j : ℕ, q+1=2^(t+d+2*j)) :
      (∑ q∈K, w q) ≤ (8/3)/((2:ℚ)^d*Y) := by
    calc (∑ q∈K, w q) ≤ ∑ q∈K, 2*(1/((q:ℚ)-1)) := by
            apply Finset.sum_le_sum
            intro q hq
            have hq2 : (2:ℚ)≤q := by exact_mod_cast (hT _ (hKT hq)).1.two_le
            simpa [w,div_eq_mul_inv] using div_le_div_of_nonneg_right (coeff_bounds B D q).2
              (show (0:ℚ)≤q-1 by linarith)
         _ = 2*∑ q∈K, 1/((q:ℚ)-1) := (Finset.mul_sum ..).symm
         _ ≤ 2*((4/3)/((2:ℚ)^d*Y)) := by
            exact mul_le_mul_of_nonneg_left (spaced_reciprocal t d K (by omega) hd hK) (by norm_num)
         _ = _ := by ring
  have point {q d : ℕ} {v : ℚ} (hd : 1≤d) (hq : q+1=2^(t+d)) (hc : coeff B D q≤v) :
      0≤w q ∧ w q≤v/((2:ℚ)^d*Y) := by
    have hq2 : 2≤q := by
      have h4 := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤t+d by omega)
      omega
    have hq2' : (2:ℚ)≤q := by exact_mod_cast hq2
    have hg := single_reciprocal (t:=t) (h:=d) (by omega) hd hq
    have hnn := (coeff_bounds B D q).1
    refine ⟨div_nonneg (by linarith) (by linarith),?_⟩
    calc w q ≤ v/((q:ℚ)-1) := div_le_div_of_nonneg_right hc (by linarith)
         _ ≤ _ := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hg (by linarith : 0≤v)
  have ha : a+1=2^(t+1) := by
    dsimp [a,mersenne]; have := Nat.one_le_two_pow (n:=t+1); omega
  have hb : b+1=2^(t+3) := by
    dsimp [b,mersenne]; have := Nat.one_le_two_pow (n:=t+3); omega
  have happ (h10 : t%10=6) : a∈B := by simp [B,h10]
  have hbpp (h4 : t%4=0) : b∈D := by simp [D,h4]
  have hmain : ∑ q∈L, w q ≤ (95/96)/Y := by
    rcases hcase with ho|⟨he,hn⟩|⟨h10,h3⟩|hm
    · have he := Nat.odd_iff.mp ho
      have hh := tail L 2 (by omega) hLT (by
        intro q hq
        obtain ⟨k,hk,hkt,_,hko⟩ := good q hq
        refine ⟨(k-(t+2))/2,?_⟩
        rw [hk]; congr 1; omega)
      refine hh.trans ?_
      field_simp [hY.ne']; linarith
    · have he' := Nat.even_iff.mp he
      have hh := tail L 3 (by omega) hLT (by
        intro q hq
        obtain ⟨k,hk,hkt,_,hko⟩ := good q hq
        have hneq : k≠t+1 := by rintro rfl; exact hn ((mem_mersenne hk) ▸ hLT hq)
        refine ⟨(k-(t+3))/2,?_⟩
        rw [hk]; congr 1; omega)
      refine hh.trans ?_
      field_simp [hY.ne']; linarith
    · have hab := point (q:=a) (d:=1) (v:=3/2) (by omega) ha (le_of_eq (coeff_B (happ h10)))
      have hh := tail (L.erase a) 5 (by omega) (Finset.Subset.trans (Finset.erase_subset _ _) hLT) (by
        intro q hq
        obtain ⟨hqa,hqL⟩ := Finset.mem_erase.mp hq
        obtain ⟨k,hk,hkt,hkp,hko⟩ := good q hqL
        have hn1 : k≠t+1 := by rintro rfl; exact hqa (mem_mersenne hk)
        have hn3 : k≠t+3 := by
          intro h
          have hh : 3∣k := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
          rcases hkp.eq_one_or_self_of_dvd _ hh with h|h <;> omega
        refine ⟨(k-(t+5))/2,?_⟩
        rw [hk]; congr 1; omega)
      refine (peel L w a hab.1).trans ((add_le_add hab.2 hh).trans ?_)
      field_simp [hY.ne']; linarith
    · have h10 : t%10=6 := by omega
      have h4 : t%4=0 := by omega
      have hab := point (q:=a) (d:=1) (v:=3/2) (by omega) ha (le_of_eq (coeff_B (happ h10)))
      have hbb := point (q:=b) (d:=3) (v:=7/4) (by omega) hb (coeff_D (hbpp h4))
      have hh := tail ((L.erase a).erase b) 7 (by omega)
        ((Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hLT)) (by
        intro q hq
        obtain ⟨hqb,hq'⟩ := Finset.mem_erase.mp hq
        obtain ⟨hqa,hqL⟩ := Finset.mem_erase.mp hq'
        obtain ⟨k,hk,hkt,hkp,hko⟩ := good q hqL
        have hn1 : k≠t+1 := by rintro rfl; exact hqa (mem_mersenne hk)
        have hn3 : k≠t+3 := by rintro rfl; exact hqb (mem_mersenne hk)
        have hn5 : k≠t+5 := by
          intro h
          have hh : 3∣k := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
          rcases hkp.eq_one_or_self_of_dvd _ hh with h|h <;> omega
        refine ⟨(k-(t+7))/2,?_⟩
        rw [hk]; congr 1; omega)
      have hrest := (peel (L.erase a) w b hbb.1).trans (add_le_add hbb.2 hh)
      refine (peel L w a hab.1).trans ((add_le_add hab.2 hrest).trans ?_)
      field_simp [hY.ne']; linarith
  apply gap_of_mass hp (by positivity) (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) hA
  refine (hSum.trans hmain).trans (le_of_eq ?_)
  dsimp [Y]
  have hpow : (0:ℚ) < 2^t := by positivity
  have h0 : (1/(2:ℚ)^t)≠1 := by
    intro h
    rw [div_eq_iff hpow.ne'] at h
    linarith
  field_simp

end E1052FixedCore.NearMersenne


namespace E1052FixedCore

open scoped BigOperators

/-- For the shallow first-layer exponents, the normalized abundance has a
uniform gap above one. -/
theorem small_abundance_gap (x : ℚ) (p : ℕ) (hxlo : 1/16 ≤ x) (hxhi : x ≤ 1/2)
    (hp : 3 ≤ p) : 1+1/24 ≤ (1+x)/(1+x^p) := by
  have hx0 : 0 ≤ x := by linarith
  have hx1 : x ≤ 1 := by linarith
  have hp3 : x^p ≤ x^3 := pow_le_pow_of_le_one hx0 hx1 hp
  have hxx : x^2 ≤ (1/2:ℚ)^2 := pow_le_pow_left₀ hx0 hxhi 2
  have hx3 : x^3 ≤ x/4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hxx hx0]
  have hxp : x^p ≤ x/4 := hp3.trans hx3
  have hpos : 0 < 1+x^p := by linarith only [pow_nonneg hx0 p]
  apply (le_div_iff₀ hpos).mpr
  linarith only [hxp, hxlo]

/-- A product below two cannot contain 24 factors with this uniform gap. -/
theorem small_abundance_card {ι : Type*} (I : Finset ι) (A : ι → ℚ)
    (hA : ∀ i ∈ I, (1+1/24:ℚ) ≤ A i) (hprod : (∏ i ∈ I, A i) < 2) :
    I.card < 24 := by
  have hp : (1+1/24:ℚ)^I.card ≤ ∏ i ∈ I, A i := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by norm_num) hA
  have hb := one_add_mul_le_pow (show (-2:ℚ) ≤ 1/24 by norm_num) I.card
  have hc : (I.card:ℚ) < 24 := by linarith only [hp, hb, hprod]
  exact_mod_cast hc

end E1052FixedCore


namespace OMA.E1052OddDivisor

open scoped BigOperators

/-- Charging a layer in each complete block of four after the first four
layers bounds the length of the full prime-power tower. -/
theorem layer_exponent_bound (B e : ℕ) (charged : Finset ℕ)
    (hcard : charged.card ≤ B)
    (hblock : ∀ k : ℕ, 1 ≤ k → 4*k+3 < e →
      ∃ r ∈ charged, 4*k ≤ r ∧ r ≤ 4*k+3) :
    e ≤ 4*B+7 := by
  classical
  by_contra! he
  let I := Finset.range (B+1)
  have hgood (i : ℕ) (hi : i ∈ I) :
      ∃ r ∈ charged, 4*(i+1) ≤ r ∧ r ≤ 4*(i+1)+3 := by
    have hi' : i < B+1 := Finset.mem_range.mp hi
    exact hblock (i+1) (by omega) (by omega)
  let f (i : ℕ) := if hi : i ∈ I then (hgood i hi).choose else 0
  have hf (i : ℕ) (hi : i ∈ I) :
      f i ∈ charged ∧ 4*(i+1) ≤ f i ∧ f i ≤ 4*(i+1)+3 := by
    simpa only [f, dif_pos hi] using (hgood i hi).choose_spec
  have hle : I.card ≤ charged.card := by
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      exact (hf i hi).1
    · intro i hi j hj h
      obtain ⟨_, hi₁, hi₂⟩ := hf i hi
      obtain ⟨_, hj₁, hj₂⟩ := hf j hj
      omega
  have hI : I.card = B+1 := Finset.card_range _
  omega

/-- Multiply the exponent bounds over the distinct prime factors. -/
theorem odd_divisor_bound {m B : ℕ} (hm : m ≠ 0)
    (h_count : m.primeFactors.card ≤ B+24)
    (h_exp : ∀ p ∈ m.primeFactors, m.factorization p ≤ 4*B+7) :
    m.divisors.card ≤ (4*B+8)^(B+24) := by
  rw [Nat.card_divisors hm]
  calc
    (∏ p ∈ m.primeFactors, (m.factorization p + 1)) ≤ ∏ _p ∈ m.primeFactors, (4*B+8) :=
      Finset.prod_le_prod' (fun p hp => Nat.succ_le_succ (h_exp p hp))
    _ = (4*B+8)^m.primeFactors.card := Finset.prod_const _
    _ ≤ (4*B+8)^(B+24) := Nat.pow_le_pow_right (by omega) h_count

end OMA.E1052OddDivisor


namespace E1052FixedCore

private theorem pow_add_period {a m d : ℕ} (h : a^d ≡ 1 [MOD m]) (k r : ℕ) :
    a^(d*k+r) ≡ a^r [MOD m] := by
  rw [pow_add, pow_mul]
  simpa only [one_pow, one_mul] using (h.pow k).mul_right (a^r)

private theorem pow_period {a m d : ℕ} (h : a^d ≡ 1 [MOD m]) (r : ℕ) :
    a^r ≡ a^(r%d) [MOD m] := by
  have hr : d*(r/d)+r%d = r := by rw [Nat.add_comm, Nat.mod_add_div]
  simpa only [hr] using pow_add_period h (r/d) (r%d)

private theorem prime_mod_ne_zero {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d) (hpd : p ≠ d) :
    p%d ≠ 0 := by
  intro h
  exact hpd ((Nat.dvd_prime_two_le hp hd).mp (Nat.dvd_of_mod_eq_zero h)).symm

private theorem fourth_mod_three (p : ℕ) (h : p%3 ≠ 0) : p^4 ≡ 1 [MOD 3] := by
  apply ((Nat.mod_modEq p 3).symm.pow 4).trans
  have hlt : p%3 < 3 := Nat.mod_lt _ (by decide)
  rcases (by omega : p%3 = 1 ∨ p%3 = 2) with h₁ | h₂
  · rw [h₁]; decide
  · rw [h₂]; decide

private theorem fourth_mod_five (p : ℕ) (h : p%5 ≠ 0) : p^4 ≡ 1 [MOD 5] := by
  apply ((Nat.mod_modEq p 5).symm.pow 4).trans
  have hlt : p%5 < 5 := Nat.mod_lt _ (by decide)
  rcases (by omega : p%5 = 1 ∨ p%5 = 2 ∨ p%5 = 3 ∨ p%5 = 4) with h₁ | h₂ | h₃ | h₄
  · rw [h₁]; decide
  · rw [h₂]; decide
  · rw [h₃]; decide
  · rw [h₄]; decide

private theorem not_prime_add_one {t d : ℕ} (hd : 2 ≤ d) (hlt : d < t+1)
    (hdvd : d ∣ t+1) : ¬ (t+1).Prime := by
  intro h
  exact (Nat.ne_of_lt hlt) ((Nat.dvd_prime_two_le h hd).mp hdvd)

private theorem mod_sixty {t : ℕ} (h₄ : t%4 = 0) (h₃ : t%3 = 1) (h₅ : t%5 = 1) :
    t%60 = 16 := by omega

/-- Every complete block of four sufficiently deep layers has one exponent
in a residue class selected by the near-Mersenne bounds. -/
theorem residue_selection {s p k : ℕ} (hpp : p.Prime) (hpodd : Odd p) (hk : 1 ≤ k) :
    ∃ r : ℕ, 4*k ≤ r ∧ r ≤ 4*k+3 ∧
      let t := 2^s*p^r
      8 ≤ t ∧ (Odd t ∨ (Even t ∧ ¬ (t+1).Prime) ∨ (t%10=6 ∧ t%3=0) ∨ t%60=16) := by
  have hp3 : 3 ≤ p := by
    have h2 := hpp.two_le
    have hodd := Nat.odd_iff.mp hpodd
    omega
  have hge (r : ℕ) (hr : 4*k ≤ r) : 8 ≤ 2^s*p^r := calc
    8 ≤ 3^2 := by decide
    _ ≤ p^2 := Nat.pow_le_pow_left hp3 2
    _ ≤ p^r := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ 2^s*p^r := by
      have hpos : 0 < (2:ℕ)^s := pow_pos (by decide) _
      have hone : 1 ≤ (2:ℕ)^s := Nat.succ_le_of_lt hpos
      simpa only [one_mul] using Nat.mul_le_mul_right (p^r) hone
  by_cases hs0 : s = 0
  · refine ⟨4*k, le_rfl, by omega, hge _ le_rfl, Or.inl ?_⟩
    simpa [hs0] using (show Odd (p^(4*k)) from hpodd.pow)
  have hs : 1 ≤ s := by omega
  have hEven (r : ℕ) : Even (2^s*p^r) := by
    have hdiv : 2 ∣ 2^s := by simpa only [pow_one] using pow_dvd_pow (2:ℕ) hs
    exact even_iff_two_dvd.mpr (dvd_mul_of_dvd_left hdiv _)
  by_cases hp5 : p = 5
  · subst p
    let r := 4*k+(s+1)%2
    have hr : 4*k ≤ r := by dsimp [r]; omega
    refine ⟨r, hr, by dsimp [r]; omega, hge r hr, Or.inr (Or.inl ⟨hEven r, ?_⟩)⟩
    have hpar : (s+r)%2 = 1 := by dsimp [r]; omega
    have hpow := pow_period (show 2^2 ≡ 1 [MOD 3] by decide) (s+r)
    rw [hpar, pow_one] at hpow
    have hmod : 2^s*5^r ≡ 2 [MOD 3] := calc
      _ ≡ 2^s*2^r [MOD 3] := (Nat.ModEq.refl _).mul ((show 5 ≡ 2 [MOD 3] by decide).pow r)
      _ = 2^(s+r) := (pow_add ..).symm
      _ ≡ 2 [MOD 3] := hpow
    have ht : (2^s*5^r)%3 = 2 := by simpa [Nat.ModEq] using hmod
    exact not_prime_add_one (d:=3) (by decide) (by have := hge r hr; omega)
      (Nat.dvd_of_mod_eq_zero (by omega))
  by_cases hpThree : p = 3
  · subst p
    let r := 4*k+s%4
    have hr : 4*k ≤ r := by dsimp [r]; omega
    refine ⟨r, hr, by dsimp [r]; omega, hge r hr, Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))⟩
    · have hm₅ : 2^s*3^r ≡ 1 [MOD 5] := calc
        _ ≡ 2^(s%4)*3^(s%4) [MOD 5] :=
          (pow_period (show 2^4 ≡ 1 [MOD 5] by decide) s).mul
            (pow_add_period (show 3^4 ≡ 1 [MOD 5] by decide) k (s%4))
        _ = 6^(s%4) := (mul_pow 2 3 (s%4)).symm
        _ ≡ 1 [MOD 5] := by simpa only [one_pow] using (show 6 ≡ 1 [MOD 5] by decide).pow (s%4)
      have h5 : (2^s*3^r)%5 = 1 := by simpa [Nat.ModEq] using hm₅
      have h2 : (2^s*3^r)%2 = 0 := Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp (hEven r))
      omega
    · have hdiv : 3 ∣ 3^r := by simpa only [pow_one] using pow_dvd_pow (3:ℕ) (by omega : 1 ≤ r)
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdiv _)
  let t := 2^s*p^(4*k)
  refine ⟨4*k, le_rfl, by omega, hge _ le_rfl, Or.inr ?_⟩
  have hP₃ : p^(4*k) ≡ 1 [MOD 3] := by
    simpa only [add_zero, pow_zero] using
      pow_add_period (fourth_mod_three p (prime_mod_ne_zero hpp (by decide) hpThree)) k 0
  have hP₅ : p^(4*k) ≡ 1 [MOD 5] := by
    simpa only [add_zero, pow_zero] using
      pow_add_period (fourth_mod_five p (prime_mod_ne_zero hpp (by decide) hp5)) k 0
  by_cases hsOdd : s%2=1
  · have h₃ := pow_period (show 2^2 ≡ 1 [MOD 3] by decide) s
    rw [hsOdd, pow_one] at h₃
    have ht₃ : t%3 = 2 := by simpa [t, Nat.ModEq] using h₃.mul hP₃
    refine Or.inl ⟨hEven _, not_prime_add_one (d:=3) (by decide) ?_ ?_⟩
    · have := hge (4*k) le_rfl
      exact (by change 3 < t+1; dsimp [t]; omega)
    · exact Nat.dvd_of_mod_eq_zero (by change (t+1)%3=0; omega)
  by_cases hsTwo : s%4=2
  · have h₅ := pow_period (show 2^4 ≡ 1 [MOD 5] by decide) s
    rw [hsTwo] at h₅
    have ht₅ : t%5 = 4 := by simpa [t, Nat.ModEq] using h₅.mul hP₅
    refine Or.inl ⟨hEven _, not_prime_add_one (d:=5) (by decide) ?_ ?_⟩
    · have := hge (4*k) le_rfl
      exact (by change 5 < t+1; dsimp [t]; omega)
    · exact Nat.dvd_of_mod_eq_zero (by change (t+1)%5=0; omega)
  have hsFour : s%4=0 := by omega
  have h₃ := pow_period (show 2^2 ≡ 1 [MOD 3] by decide) s
  rw [show s%2=0 by omega, pow_zero] at h₃
  have h₅ := pow_period (show 2^4 ≡ 1 [MOD 5] by decide) s
  rw [hsFour, pow_zero] at h₅
  have ht₃ : t%3 = 1 := by simpa [t, Nat.ModEq] using h₃.mul hP₃
  have ht₅ : t%5 = 1 := by simpa [t, Nat.ModEq] using h₅.mul hP₅
  have ht₄ : t%4 = 0 := by
    have hd : 4 ∣ 2^s := by exact pow_dvd_pow (2:ℕ) (by omega : 2 ≤ s)
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _)
  exact Or.inr (Or.inr (mod_sixty ht₄ ht₃ ht₅))

end E1052FixedCore

namespace E1052FixedCore

open scoped BigOperators
open E1052CoreForest E1052FixedLayers

/-- A clean quotient block has abundance determined by its layer exponents. -/
theorem clean_layer_abundance {a c C p t Q : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) (hp : 3 ≤ p) (ht : 0 < t)
    (hQodd : Odd Q) (hQgt : 1 < Q) (hQdvd : Q ∣ 2^a+1)
    (hclean : Clean S c Q) (hrel : 2^(p*t)+1 = (2^t+1)*Q) :
    abundance (block S Q) = (1+1/(2:ℚ)^t)/(1+(1/(2:ℚ)^t)^p) := by
  obtain ⟨W,hW⟩ := h.clean_abundance hQodd hQgt hQdvd hclean
  have hQ0 : (Q:ℚ) ≠ 0 := by
    exact_mod_cast (show Q ≠ 0 by omega)
  have hpos : 1 < abundance (block S Q) :=
    one_lt_abundance (fun q hq => (h.primes q (block_subset S Q hq)).1.pos)
      (h.clean_nonempty hQodd hQgt hQdvd hclean)
  apply normalize_abundance hp ht hrel hpos (h.abundance_lt_two (block_subset S Q))
  rw [mul_comm]
  exact (eq_div_iff hQ0).mp hW

/-- The near-Mersenne obstruction rules out a clean block in these exponent cases. -/
theorem clean_layer_impossible {a c C p t Q : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) (hp : 3 ≤ p) (ht : 8 ≤ t)
    (hQodd : Odd Q) (hQgt : 1 < Q) (hQdvd : Q ∣ 2^a+1)
    (hclean : Clean S c Q) (hrel : 2^(p*t)+1 = (2^t+1)*Q)
    (hcase : Odd t ∨ (Even t ∧ mersenne (t+1) ∉ block S Q) ∨
      (t%10=6 ∧ t%3=0) ∨ t%60=16) : False := by
  apply NearMersenne.impossible (block S Q) hp ht _ _ _
    (clean_layer_abundance h hp (by omega) hQodd hQgt hQdvd hclean hrel) hcase
  · intro q hq
    exact ⟨(h.primes q (block_subset S Q hq)).1,(h.primes q (block_subset S Q hq)).2.1⟩
  · intro q hq r hr hr2 hd
    exact h.clean_shift_closed hclean hq hr hr2 hd
  · intro r hr q hq q' hq' hdiv hdiv'
    exact h.parent_unique ⟨block_subset S Q hq,block_subset S Q hr,hdiv⟩
      ⟨block_subset S Q hq',block_subset S Q hr,hdiv'⟩

end E1052FixedCore

namespace E1052FixedCore

open scoped BigOperators
open E1052CoreForest E1052FixedLayers

/-- Distinct odd primes use disjoint first-layer blocks. Core charges account for
at most the core valuation budget, and clean blocks contribute at most 24 more. -/
theorem distinct_count {a c C m s : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) (ha : a=2^s*m) (hm : Odd m) :
    m.primeFactors.card ≤ (∑ r ∈ c.primeFactors,c.factorization r)+24 := by
  classical
  let I := m.primeFactors
  let Q p := layer s p 0
  let G := I.filter fun p => Clean S c (Q p)
  let t : ℕ := 2^s
  have hdiv : (∏ p ∈ I,Q p) ∣ 2^a+1 := by
    rw [ha]
    exact first_layer_product_dvd hm s
  have hpo (p : ℕ) (hp : p ∈ I) : Odd p := by
    obtain ⟨v,hv⟩ := Nat.dvd_of_mem_primeFactors hp
    exact (Nat.odd_mul.mp (hv ▸ hm)).1
  have hp3 (p : ℕ) (hp : p ∈ I) : 3 ≤ p := by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have := Nat.odd_iff.mp (hpo p hp)
    omega
  have hQgt (p : ℕ) (hp : p ∈ I) : 1 < Q p := layer_gt_one s p 0 (by have := hp3 p hp; omega) (hpo p hp)
  have hQodd (p : ℕ) (hp : p ∈ I) : Odd (Q p) := layer_odd s p 0 (by have := hp3 p hp; omega) (hpo p hp)
  have hQdvd (p : ℕ) (hp : p ∈ I) : Q p ∣ 2^a+1 := (Finset.dvd_prod_of_mem Q hp).trans hdiv
  have hrel (p : ℕ) (hp : p ∈ I) : 2^(p*t)+1=(2^t+1)*Q p := by
    simpa [t,Q] using layer_eq s p 0 (hpo p hp)
  have hpart : G.card + (I.filter fun p => ¬ Clean S c (Q p)).card = I.card :=
    Finset.card_filter_add_card_filter_not (s := I) (fun p => Clean S c (Q p))
  have hbad := h.charged_card_le I Q hQgt hdiv
  have hG : G.card ≤ 24 := by
    by_cases ht : 8 ≤ t
    · have hs : s ≠ 0 := by
        intro hs
        simp [t,hs] at ht
      have hEven : Even t := by
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hs
        refine ⟨2^k, ?_⟩
        simp [t,hk,pow_succ,Nat.mul_comm,Nat.two_mul]
      have hShared (p : ℕ) (hp : p ∈ G) : mersenne (t+1) ∈ block S (Q p) := by
        obtain ⟨hp,hclean⟩ := Finset.mem_filter.mp hp
        by_contra hMissing
        exact clean_layer_impossible h (hp3 p hp) ht (hQodd p hp) (hQgt p hp)
          (hQdvd p hp) hclean (hrel p hp) (Or.inr (Or.inl ⟨hEven,hMissing⟩))
      have hSingle : G.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro p hp p' hp'
        by_contra hne
        exact Finset.disjoint_left.mp
          (h.blocks_disjoint I Q hdiv (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp').1 hne)
          (hShared p hp) (hShared p' hp')
      omega
    · have hs : s ≤ 2 := by
        by_contra hlarge
        have hlarge' : 3 ≤ s := by omega
        have hpower := Nat.pow_le_pow_right (show 0 < 2 by decide) hlarge'
        exact ht hpower
      have ht4 : t ≤ 4 := Nat.pow_le_pow_right (by decide) hs
      have ht1 : 1 ≤ t := Nat.pow_pos (by decide)
      let x : ℚ := 1/(2:ℚ)^t
      have hxlo : 1/16 ≤ x := by
        have hpower : (2:ℚ)^t ≤ 16 := by
          calc
            _ ≤ (2:ℚ)^4 := pow_le_pow_right₀ (by norm_num) ht4
            _ = _ := by norm_num
        exact one_div_le_one_div_of_le (by positivity) hpower
      have hxhi : x ≤ 1/2 := by
        have hpower : 2 ≤ (2:ℚ)^t := by
          calc
            _ = (2:ℚ)^1 := by norm_num
            _ ≤ _ := pow_le_pow_right₀ (by norm_num) ht1
        exact one_div_le_one_div_of_le (by norm_num) hpower
      have hgap : ∀ p ∈ G, (1+1/24:ℚ) ≤ abundance (block S (Q p)) := by
        intro p hp
        obtain ⟨hp,hclean⟩ := Finset.mem_filter.mp hp
        rw [clean_layer_abundance h (hp3 p hp) ht1 (hQodd p hp) (hQgt p hp)
          (hQdvd p hp) hclean (hrel p hp)]
        exact small_abundance_gap x p hxlo hxhi (hp3 p hp)
      have hGdiv : (∏ p ∈ G,Q p) ∣ 2^a+1 :=
        (Finset.prod_dvd_prod_of_subset _ _ Q (Finset.filter_subset _ _)).trans hdiv
      exact (small_abundance_card G _ hgap (h.blocks_abundance_lt_two G Q hGdiv)).le
  change I.card ≤ _
  omega

end E1052FixedCore

namespace E1052FixedCore
open E1052CoreForest E1052FixedLayers
open scoped BigOperators

/-- A prime divisor of the odd part of the binary exponent can occur in at
most four layers per unit of the core budget, with seven boundary layers. -/
theorem exponent_count {a c C s m p : ℕ} {S : Finset ℕ}
    (h : Completion a c C S) (ha : a=2^s*m) (hm : Odd m) (hp : p∈m.primeFactors) :
    m.factorization p ≤ 4*(∑ q∈c.primeFactors,c.factorization q)+7 := by
  classical
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpo : Odd p := by
    obtain ⟨v,hv⟩ := Nat.dvd_of_mem_primeFactors hp
    exact (Nat.odd_mul.mp (hv ▸ hm)).1
  have hp3 : 3≤p := by
    have := hpp.two_le
    have := Nat.odd_iff.mp hpo
    omega
  let I := Finset.range (m.factorization p)
  let Q := layer s p
  have hd : (∏ r∈I,Q r) ∣ 2^a+1 := by
    rw [ha]
    exact layer_product_dvd hm s p (m.factorization p) hpo (Nat.ordProj_dvd m p)
  have hcost := h.charged_card_le I Q (fun r _ => layer_gt_one s p r (by omega) hpo) hd
  apply OMA.E1052OddDivisor.layer_exponent_bound _ _ _ hcost
  intro k hk hend
  obtain ⟨r,hr1,hr2,ht,H⟩ := residue_selection hpp hpo hk (s:=s)
  have hr : r∈I := Finset.mem_range.mpr (by omega)
  refine ⟨r,Finset.mem_filter.mpr ⟨hr,?_⟩,hr1,hr2⟩
  intro hclean
  have hQdvd : Q r ∣ 2^a+1 := (Finset.dvd_prod_of_mem Q hr).trans hd
  apply clean_layer_impossible h hp3 ht (layer_odd s p r (by omega) hpo)
    (layer_gt_one s p r (by omega) hpo) hQdvd hclean (layer_eq s p r hpo)
  rcases H with hodd|⟨heven,hcomp⟩|h3|h16
  · exact Or.inl hodd
  · refine Or.inr (Or.inl ⟨heven,?_⟩)
    intro hmem
    have hsmem := block_subset S (Q r) hmem
    exact hcomp (Nat.Prime.of_mersenne (h.primes _ hsmem).1)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h16))

end E1052FixedCore

namespace E1052FixedCore

open scoped BigOperators

def coreNumerator (c : ℕ) : ℕ :=
  ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)

theorem coreNumerator_ge {c : ℕ} (hc : c ≠ 0) : c ≤ coreNumerator c := by
  calc
    c = ∏ p ∈ c.primeFactors, p ^ c.factorization p :=
      Nat.prod_primeFactors_pow_factorization hc
    _ ≤ coreNumerator c := by
      apply Finset.prod_le_prod'
      intro p hp
      omega

theorem completion_of_factorized {a c : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (2 ^ a + 1) * coreNumerator c * (∏ p ∈ S, (1+p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    E1052CoreForest.Completion a c (coreNumerator c) S := by
  refine ⟨hc.pos, hc, coreNumerator_ge hc.pos.ne', ?_, ?_⟩
  · intro p hp
    refine ⟨(hS p hp).1, ?_, ?_⟩
    · intro he
      apply (hS p hp).2
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c
    · intro hd
      exact (hS p hp).2 (dvd_mul_of_dvd_right hd _)
  · simpa only [Nat.add_comm 1, pow_succ, Nat.mul_assoc, Nat.mul_comm 2] using hbal

theorem odd_exponent_decomposition {a : ℕ} (ha : a ≠ 0) :
    Odd (ordCompl[2] a) ∧ a = 2 ^ a.factorization 2 * ordCompl[2] a := by
  refine ⟨Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two ha), ?_⟩
  exact (Nat.ordProj_mul_ordCompl_eq_self a 2).symm

end E1052FixedCore

end OddPartTransfer

private theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

open OddPartTransfer.E1052FixedCore in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R1.H1 := by
  intro c hc _
  let B := ∑ p ∈ c.primeFactors, c.factorization p
  refine ⟨(4*B+8)^(B+24), ?_⟩
  intro a S
  dsimp only
  intro ha _ _ hS hbal
  rw [sigma_power_two_times (by omega) hc] at hbal
  have hctx := completion_of_factorized (by omega : 0 < a) hc hS hbal
  obtain ⟨hm, heq⟩ := odd_exponent_decomposition (by omega : a ≠ 0)
  apply (Finset.card_le_card (Finset.erase_subset _ _)).trans
  apply OddPartTransfer.OMA.E1052OddDivisor.odd_divisor_bound hm.pos.ne'
  · exact distinct_count hctx heq hm
  · intro p hp
    exact exponent_count hctx heq hm hp
