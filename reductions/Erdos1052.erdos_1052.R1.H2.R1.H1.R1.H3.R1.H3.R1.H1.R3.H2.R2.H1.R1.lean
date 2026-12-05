import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R2

/-!
Forest count for the moving window. Let U be the simple primes p = 1 mod 3 of n in the
window. Join p to c when c is in U and c divides p+1. A simple odd prime c of a unitary
perfect number divides 1+r^e for at most one prime power r^e of n, so every c has at most
one parent and U is a forest. Hence |U| <= (number of leaves) * (depth). H1 bounds the
leaves (window primes p with no simple prime = 1 mod 3 of n dividing p+1, so p+1 is built
from 2, q and repeated primes only); H2 bounds the depth (descending chains
c_0, c_1, ... with c_{i+1} dividing c_i + 1).
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R3.H2.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R3.H2.R2.H1
-- Credit: @survexman

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R2_H1_R1

/-- Leaves: window primes p whose p+1 has no simple prime factor congruent to 1 mod 3 of n. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ D : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        (4*q ≤ p+1 ∨ 1 < Nat.gcd (n.factorization p) (q-1)))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∃ c ∈ S, c%3=2 ∧ n.factorization c % 2=0 ∧
    (2^padicValNat 2 n+1).factorization c % 2=1 ∧
    ∃ r ∈ n.primeFactors, 3<r ∧ r≠c ∧ (1+r^n.factorization r).factorization c % 2=1) → A ≤ padicValNat 2 n →
    (n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1 ∧
      p ≤ D*(Nat.primeCounting (D*(padicValNat 2 n+2))+1) ∧
      ∀ c ∈ n.primeFactors, c % 3 = 1 → n.factorization c = 1 → ¬ c ∣ p + 1)).card ≤ K

/-- Depth: no descending chain of L+1 window primes with each dividing its predecessor plus one. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ D : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        (4*q ≤ p+1 ∨ 1 < Nat.gcd (n.factorization p) (q-1)))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∃ c ∈ S, c%3=2 ∧ n.factorization c % 2=0 ∧
    (2^padicValNat 2 n+1).factorization c % 2=1 ∧
    ∃ r ∈ n.primeFactors, 3<r ∧ r≠c ∧ (1+r^n.factorization r).factorization c % 2=1) → A ≤ padicValNat 2 n →
    ¬ ∃ c : ℕ → ℕ, (∀ i ≤ L, c i ∈ n.primeFactors ∧ c i % 3 = 1 ∧ n.factorization (c i) = 1 ∧
      c i ≤ D*(Nat.primeCounting (D*(padicValNat 2 n+2))+1)) ∧ ∀ i < L, c (i+1) ∣ c i + 1

/-- A simple odd prime c of a unitary perfect n divides 1 + r^e for at most one prime power r^e ‖ n. -/
theorem simple_prime_one_source {n c r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (cp : c.Prime) (c2 : c ≠ 2) (hc : n.factorization c = 1)
    (hr : r ∈ n.primeFactors) (hs : s ∈ n.primeFactors)
    (dr : c ∣ 1 + r ^ n.factorization r) (ds : c ∣ 1 + s ^ n.factorization s) : r = s := by
  by_contra ne
  have cnd : ¬ c ∣ 2 := fun d => c2 ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_two).mp d)
  let v := fun t : ℕ => (1+t^n.factorization t).factorization c
  have budget : (∑ t ∈ n.primeFactors, v t) = 1 := by
    have e := congrArg (fun x : ℕ => x.factorization c)
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn)
    simp only [Nat.factorization_prod (fun t (_ : t ∈ n.primeFactors) => by positivity :
        ∀ t ∈ n.primeFactors, (1+t^n.factorization t) ≠ 0), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide : 2≠0) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd cnd,zero_add] at e
    rw [← hc]; exact e
  have pr : 0 < v r := cp.factorization_pos_of_dvd (by positivity) dr
  have ps : 0 < v s := cp.factorization_pos_of_dvd (by positivity) ds
  have sm : s ∈ n.primeFactors.erase r := Finset.mem_erase.mpr ⟨fun h => ne h.symm, hs⟩
  have more := Finset.single_le_sum (f:=v) (fun i _ => Nat.zero_le (v i)) sm
  rw [← Finset.add_sum_erase _ _ hr] at budget
  omega

theorem iter_sub (F : Finset ℕ → Finset ℕ) (hsub : ∀ V, F V ⊆ V) (U : Finset ℕ) (i : ℕ) :
    F^[i] U ⊆ U := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (hsub _).trans ih

theorem layer (R : ℕ → ℕ → Prop) (F : Finset ℕ → Finset ℕ)
    (hF : ∀ V p, p ∈ F V ↔ p ∈ V ∧ ∃ c ∈ V, R p c) (U : Finset ℕ)
    (inj : ∀ p p' c, p ∈ U → p' ∈ U → c ∈ U → R p c → R p' c → p = p') (i : ℕ) :
    (F^[i] U \ F^[i+1] U).card ≤ (U \ F U).card := by
  have hsub : ∀ V, F V ⊆ V := fun V p hp => ((hF V p).mp hp).1
  induction i with
  | zero => simp
  | succ i ih =>
    refine le_trans ?_ ih
    rw [Function.iterate_succ_apply' F (i+1) U, Function.iterate_succ_apply' F i U]
    have hV := iter_sub F hsub U i
    generalize F^[i] U = V at hV
    apply Finset.card_le_card_of_forall_subsingleton (fun p c => R p c)
    · intro p hp
      obtain ⟨p1, p2⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨pV, c, cV, rc⟩ := (hF V p).mp p1
      refine ⟨c, Finset.mem_sdiff.mpr ⟨cV, fun cF => p2 ((hF (F V) p).mpr ⟨p1, c, cF, rc⟩)⟩, rc⟩
    · intro c hc p hp p' hp'
      have cU := hV (Finset.mem_sdiff.mp hc).1
      have pU := hV (hsub V (Finset.mem_sdiff.mp hp.1).1)
      have pU' := hV (hsub V (Finset.mem_sdiff.mp hp'.1).1)
      exact inj p p' c pU pU' cU hp.2 hp'.2

theorem total (R : ℕ → ℕ → Prop) (F : Finset ℕ → Finset ℕ)
    (hF : ∀ V p, p ∈ F V ↔ p ∈ V ∧ ∃ c ∈ V, R p c) (U : Finset ℕ)
    (inj : ∀ p p' c, p ∈ U → p' ∈ U → c ∈ U → R p c → R p' c → p = p') (L : ℕ) :
    U.card ≤ L * (U \ F U).card + (F^[L] U).card := by
  have hsub : ∀ V, F V ⊆ V := fun V p hp => ((hF V p).mp hp).1
  induction L with
  | zero => simp
  | succ L ih =>
    have lay := layer R F hF U inj L
    have sub : F^[L+1] U ⊆ F^[L] U := by
      rw [Function.iterate_succ_apply']
      exact hsub _
    have split := Finset.card_sdiff_add_card_eq_card sub
    have e : (L+1) * (U \ F U).card = L * (U \ F U).card + (U \ F U).card := by ring
    omega

theorem chain_of_iter (R : ℕ → ℕ → Prop) (F : Finset ℕ → Finset ℕ)
    (hF : ∀ V p, p ∈ F V ↔ p ∈ V ∧ ∃ c ∈ V, R p c) (U : Finset ℕ) (i : ℕ) :
    ∀ p, p ∈ F^[i] U → ∃ c : ℕ → ℕ, c 0 = p ∧ (∀ j ≤ i, c j ∈ U) ∧ ∀ j < i, R (c j) (c (j+1)) := by
  have hsub : ∀ V, F V ⊆ V := fun V p hp => ((hF V p).mp hp).1
  induction i with
  | zero =>
    intro p hp
    refine ⟨fun _ => p, rfl, fun j _ => by simpa using hp, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ i ih =>
    intro p hp
    rw [Function.iterate_succ_apply'] at hp
    obtain ⟨pV, d, dV, rd⟩ := (hF _ p).mp hp
    obtain ⟨c, c0, cU, cR⟩ := ih d dV
    refine ⟨fun j => Nat.casesOn j p c, rfl, ?_, ?_⟩
    · rintro (_ | j) hj
      · exact iter_sub F hsub U i pV
      · exact cU j (by omega)
    · rintro (_ | j) hj
      · show R p (c 0)
        rw [c0]; exact rd
      · exact cR j (by omega)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R2.H1 := by
  classical
  rintro ⟨K, leaves⟩ ⟨L, depth⟩
  refine ⟨L * K, fun D => ?_⟩
  obtain ⟨A₁, h₁⟩ := leaves D
  obtain ⟨A₂, h₂⟩ := depth D
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn S hS hcard hbad h3 ha hw hsupply hshared hA
  have l₁ := h₁ n hn S hS hcard hbad h3 ha hw hsupply hshared (le_trans (le_max_left _ _) hA)
  have l₂ := h₂ n hn S hS hcard hbad h3 ha hw hsupply hshared (le_trans (le_max_right _ _) hA)
  generalize hX : D*(Nat.primeCounting (D*(padicValNat 2 n+2))+1) = X at l₁ l₂ ⊢
  let U := n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1 ∧ p ≤ X)
  change U.card ≤ L * K
  let R : ℕ → ℕ → Prop := fun p c => c ∣ p + 1
  let F : Finset ℕ → Finset ℕ := fun V => V.filter (fun p => ∃ c ∈ V, R p c)
  have hF : ∀ V p, p ∈ F V ↔ p ∈ V ∧ ∃ c ∈ V, R p c := fun V p => Finset.mem_filter
  have memU : ∀ p, p ∈ U ↔ p ∈ n.primeFactors ∧ p % 3 = 1 ∧ n.factorization p = 1 ∧ p ≤ X :=
    fun p => Finset.mem_filter
  have odd : ∀ p, p ∈ n.primeFactors → p % 3 = 1 → p % 2 = 1 := by
    intro p pf p3
    rcases (Nat.prime_of_mem_primeFactors pf).eq_two_or_odd with h | h
    · omega
    · exact h
  have inj : ∀ p p' c, p ∈ U → p' ∈ U → c ∈ U → R p c → R p' c → p = p' := by
    intro p p' c hp hp' hc r r'
    obtain ⟨pf, _, pe, _⟩ := (memU p).mp hp
    obtain ⟨pf', _, pe', _⟩ := (memU p').mp hp'
    obtain ⟨cf, c3, ce, _⟩ := (memU c).mp hc
    refine simple_prime_one_source hn (Nat.prime_of_mem_primeFactors cf) (by omega) ce pf pf' ?_ ?_
    · rw [pe, pow_one, add_comm]; exact r
    · rw [pe', pow_one, add_comm]; exact r'
  have tot := total R F hF U inj L
  have leafBound : (U \ F U).card ≤ K := by
    refine le_trans (Finset.card_le_card ?_) l₁
    intro p hp
    obtain ⟨pU, pF⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨pf, p3, pe, pX⟩ := (memU p).mp pU
    refine Finset.mem_filter.mpr ⟨pf, p3, pe, pX, ?_⟩
    intro c cf c3 ce cd
    apply pF
    refine (hF U p).mpr ⟨pU, c, (memU c).mpr ⟨cf, c3, ce, ?_⟩, cd⟩
    have := Nat.le_of_dvd (Nat.succ_pos p) cd
    have := odd p pf p3
    have := odd c cf c3
    omega
  have empty : (F^[L] U).card = 0 := by
    rw [Finset.card_eq_zero]
    by_contra ne
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr ne
    obtain ⟨c, _, cU, cR⟩ := chain_of_iter R F hF U L p hp
    exact l₂ ⟨c, fun i hi => (memU (c i)).mp (cU i hi), cR⟩
  calc U.card ≤ L * (U \ F U).card + (F^[L] U).card := tot
    _ ≤ L * K := by rw [empty, add_zero]; exact Nat.mul_le_mul_left L leafBound

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R2_H1_R1
