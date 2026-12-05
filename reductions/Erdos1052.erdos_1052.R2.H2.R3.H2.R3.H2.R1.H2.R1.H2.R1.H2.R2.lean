import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R1.H2.R1.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R1.H2.R1.H2.R1.H2
-- Credit: @smrivero

-- uses note #319722
-- The fixed-seed factorization, squarefreeness and larger-supplier lemmas below
-- follow @mattdorman's first reduction of this step. The residue calculation
-- also occurs in @anuragbhatnagar's four-prime branch. Here we ascend through
-- every supplier in the class, including mixed edges, to its external boundary.

-- Whenever a sixth edge follows, a second sieve identifies the reversal
-- exactly from the residues of nodes 0, 3 and 5 modulo 7. The two hypotheses
-- count this arithmetic statistic and leave at most one terminal reversal.

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2

open Nat Finset
open scoped BigOperators

/-- The external supplier also consumes an odd prime factor of the fixed core. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ L : ℕ, ∀ g M : ℕ → ℕ, (∀ i ≤ L, g i ∈ S) →
      (∀ i < L, g i%480=223 ∧ 1+g i=M i*g (i+1) ∧ (M i=128 ∨ M i=2048)) →
      (∏ v ∈ c.primeFactors, (1 + v ^ c.factorization v)) < g 0 →
      ∀ r s q : ℕ, r ∈ S → s ∈ S → r % 120 = 103 → s % 120 ≠ 103 →
      Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y % 120 = 103 ∧ x < y ∧ x ∣ 1+y)
        (g 0) r →
      r < s → q ∈ c.primeFactors → q ≠ r → r*q ∣ 1+s →
      ((range L).filter (fun i => i+5<L ∧ ((g i : ZMod 7)=2 ∨ (g i : ZMod 7)=4) ∧
        (g (i+3) : ZMod 7)=5 ∧ (g (i+5) : ZMod 7)+1=(g i : ZMod 7))).card ≤ K

/-- The external supplier feeds two distinct squarefree primes and is coprime to the core after shifting. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ L : ℕ, ∀ g M : ℕ → ℕ, (∀ i ≤ L, g i ∈ S) →
      (∀ i < L, g i%480=223 ∧ 1+g i=M i*g (i+1) ∧ (M i=128 ∨ M i=2048)) →
      (∏ v ∈ c.primeFactors, (1 + v ^ c.factorization v)) < g 0 →
      ∀ r s q : ℕ, r ∈ S → s ∈ S → r % 120 = 103 → s % 120 ≠ 103 →
      Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y % 120 = 103 ∧ x < y ∧ x ∣ 1+y)
        (g 0) r →
      r < s → (1+s).Coprime c → q ∈ S → q ≠ r → r*q ∣ 1+s → (∀ i ≤ L, q ≠ g i) →
      ((range L).filter (fun i => i+5<L ∧ ((g i : ZMod 7)=2 ∨ (g i : ZMod 7)=4) ∧
        (g (i+3) : ZMod 7)=5 ∧ (g (i+5) : ZMod 7)+1=(g i : ZMod 7))).card ≤ K

theorem fixed_seed_factorization {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]
theorem support_square_not_dvd {b d q : ℕ} {T : Finset ℕ}
    (hp : ∀ t ∈ T, t.Prime ∧ t ≠ 2 ∧ ¬ t ∣ d) (hq : q ∈ T) :
    ¬ q ^ 2 ∣ 2 ^ b * d * ∏ t ∈ T, t := by
  obtain ⟨hprime, htwo, hd⟩ := hp q hq
  have hq2 : ¬ q ∣ 2 := fun h => htwo ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hprime.ne_one)
  have hrem : ¬ q ∣ ∏ t ∈ T.erase q, t := by
    intro h
    obtain ⟨p, hmem, hdiv⟩ := (hprime.prime.dvd_finsetProd_iff id).mp h
    have hpq := Finset.mem_erase.mp hmem
    exact hpq.1 ((Nat.prime_dvd_prime_iff_eq hprime (hp p hpq.2).1).mp hdiv).symm
  intro hsquare
  have hsplit : 2 ^ b * d * (∏ t ∈ T, t) = q * (2 ^ b * d * ∏ t ∈ T.erase q, t) := by
    rw [← Finset.mul_prod_erase T (fun t => t) hq]
    ring
  rw [hsplit, pow_two, mul_dvd_mul_iff_left hprime.ne_zero] at hsquare
  rcases hprime.dvd_mul.mp hsquare with hleft | hright
  · rcases hprime.dvd_mul.mp hleft with hpow | hodd
    · exact hq2 (hprime.dvd_of_dvd_pow hpow)
    · exact hd hodd
  · exact hrem hright

theorem excludes_binary_seed {p a : ℕ} (hp : p.Prime) (res : p%120=103) : ¬p ∣ 2^a+1 := by
  intro dv
  let : Fact p.Prime := ⟨hp⟩
  have twoSquare := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (Or.inr (by omega))
  have h := (ZMod.natCast_eq_zero_iff _ p).mpr dv
  push_cast at h
  have neg : (2:ZMod p)^a = -1 := by linear_combination h
  have square : IsSquare (-1 : ZMod p) := neg ▸ twoSquare.pow a
  have := ZMod.exists_sq_eq_neg_one_iff.mp square
  omega

theorem supplier_above {p s : ℕ} (hp : p.Prime) (hs : s.Prime)
    (p2 : p≠2) (s2 : s≠2) (dvd : p ∣ 1+s) : p<s := by
  obtain ⟨v,eq⟩ := dvd
  have twop := hp.two_le
  obtain ⟨j,jOdd⟩ := hp.eq_two_or_odd'.resolve_left p2
  obtain ⟨i,iOdd⟩ := hs.eq_two_or_odd'.resolve_left s2
  by_cases large : 2≤v
  · have h := Nat.mul_le_mul_left p large
    omega
  · rcases (show v=0 ∨ v=1 by omega) with rfl|rfl
    · simp at eq
    · rw [Nat.mul_one] at eq
      omega

lemma pure_trap {p s j : ℕ} (hp : p % 120 = 103) (hs : s.Prime)
    (h : 1 + s = 2^j*p) (hlt : p < s) : s % 120 = 103 := by
  have p15 : p%15=13 := by omega
  have no3 : ¬3∣s := by
    intro h
    rcases (Nat.dvd_prime hs).mp h with one|eq <;> omega
  have no5 : ¬5∣s := by
    intro h
    rcases (Nat.dvd_prime hs).mp h with one|eq <;> omega
  have phase (t : ℕ) : 2^t%15=(if t%4=0 then 1 else if t%4=1 then 2 else if t%4=2 then 4 else 8) := by
    induction t with
    | zero => decide
    | succ t ih => rw [pow_succ,Nat.mul_mod,ih]; split_ifs <;> omega
  have test := congrArg (·%15) h
  change (1+s)%15=(2^j*p)%15 at test
  rw [Nat.mul_mod,phase,p15] at test
  have cls : j%4=3 ∧ s%15=13 := by split_ifs at test <;> omega
  have h8 : 8 ∣ 1+s := h ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 3≤j)) _
  have mod8 : s % 8 = 7 := by omega
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 15 8)).mp
    (show Nat.ModEq 15 s 103 ∧ Nat.ModEq 8 s 103 from ⟨cls.2,mod8⟩)

/-- A maximal reachable prime has no larger supplier in the residue class. -/
theorem boundary_vertex {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) (res : p % 120 = 103) :
    ∃ r ∈ S, p ≤ r ∧ r % 120 = 103 ∧
      Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y % 120 = 103 ∧ x < y ∧ x ∣ 1+y) p r ∧
      (∀ s ∈ S, r < s → r ∣ 1+s → s % 120 ≠ 103) := by
  classical
  let edge (x y : ℕ) := y ∈ S ∧ y % 120 = 103 ∧ x < y ∧ x ∣ 1+y
  let V := S.filter (fun n => n % 120 = 103 ∧ Relation.ReflTransGen edge p n)
  have start : p ∈ V := mem_filter.mpr ⟨hp, res, .refl⟩
  let r := V.max' ⟨p,start⟩
  have hr : r ∈ V := max'_mem _ _
  obtain ⟨member,cls,path⟩ := mem_filter.mp hr
  refine ⟨r, member, le_max' _ _ start, cls, path, ?_⟩
  intro s hs hlt hd inside
  have extend : edge r s := ⟨hs, inside, hlt, hd⟩
  have hv : s ∈ V := mem_filter.mpr ⟨hs, inside, path.tail extend⟩
  exact hlt.not_ge (le_max' _ _ hv)

/-- At an external boundary above the fixed seed, the odd cofactor is forced.
    Squarefreeness makes the two children distinct. -/
theorem crossing {a c : ℕ} {S : Finset ℕ} (apos : 0 < a) (odd : Odd c)
    (primes : ∀ v ∈ S, v.Prime ∧ ¬v ∣ 2^a*c)
    (balance : (∏ v ∈ (2^a*c).primeFactors, (1+v^(2^a*c).factorization v)) *
      (∏ v ∈ S, (1+v)) = (2*(2^a*c)) * (∏ v ∈ S, v))
    {p : ℕ} (hp : p ∈ S) (res : p % 120 = 103)
    (above : (∏ v ∈ c.primeFactors, (1+v^c.factorization v)) < p)
    (boundary : ∀ s ∈ S, p < s → p ∣ 1+s → s % 120 ≠ 103) :
    ∃ s ∈ S, s % 120 ≠ 103 ∧ p < s ∧
      ((∃ q ∈ c.primeFactors, q ≠ p ∧ p*q ∣ 1+s) ∨
        ((1+s).Coprime c ∧ ∃ q ∈ S, q ≠ p ∧ p*q ∣ 1+s)) := by
  have c0 := odd.pos.ne'
  have rightEq : 2*(2^a*c)=2^(a+1)*c := by rw [pow_succ]; ac_rfl
  rw [fixed_seed_factorization apos odd c0,rightEq] at balance
  let F := ∏ q∈c.primeFactors,(1+q^c.factorization q)
  have Fpos : 0<F := prod_pos fun _ _ => by omega
  have pp := (primes p hp).1
  have hit : p ∣ (2^a+1)*F*(∏ q∈S,(1+q)) := balance ▸
    dvd_mul_of_dvd_right (dvd_prod_of_mem id hp) _
  rcases pp.dvd_mul.mp hit with seed|tail
  · rcases pp.dvd_mul.mp seed with first|fixed
    · exact (excludes_binary_seed pp res first).elim
    · exact (above.not_ge (Nat.le_of_dvd Fpos fixed)).elim
  · obtain ⟨s,hs,div⟩ := (pp.prime.dvd_finsetProd_iff (fun z : ℕ => 1+z)).mp tail
    have twoCore : 2 ∣ 2^a*c := dvd_mul_of_dvd_left (dvd_pow_self 2 apos.ne') _
    have smalls (t : ℕ) (ht : t∈S) : t.Prime ∧ t≠2 ∧ ¬t∣c := by
      obtain ⟨tp,notCore⟩ := primes t ht
      exact ⟨tp,fun eq => notCore (eq.symm ▸ twoCore),
        fun dv => notCore (dvd_mul_of_dvd_right dv _)⟩
    have big := supplier_above pp (primes s hs).1 (smalls p hp).2.1 (smalls s hs).2.1 div
    have out := boundary s hs big div
    refine ⟨s,hs,out,big,?_⟩
    by_cases cop : (1+s).Coprime c
    · right
      refine ⟨cop,?_⟩
      obtain ⟨k,factors⟩ := div
      have mixedK : ¬ ∃ j : ℕ, k=2^j := by
        rintro ⟨j,rfl⟩
        exact out (pure_trap res (primes s hs).1 (by simpa only [Nat.mul_comm p] using factors) big)
      have k0 : k≠0 := by rintro rfl; simp at factors
      obtain ⟨q,qp,qk,q2⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ k ∧ q≠2 := by
        by_contra! onlyTwo
        exact mixedK ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd k0 (fun qr qd => onlyTwo _ qr qd)⟩
      have mixed : p*q ∣ 1+s := factors ▸ Nat.mul_dvd_mul dvd_rfl qk
      have qs : q ∣ 1+s := (dvd_mul_left q p).trans mixed
      have qc : ¬q ∣ c := fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,qp,qs,h⟩) cop
      have supply : 1+s ∣ 2^(a+1)*c*(∏ v ∈ S, v) := balance ▸
        dvd_mul_of_dvd_right (dvd_prod_of_mem (fun z : ℕ => 1+z) hs) _
      have ne : q ≠ p := by
        rintro rfl
        exact support_square_not_dvd smalls hp ((by simpa only [pow_two] using mixed :
          q^2 ∣ 1+s).trans supply)
      have qsupport : q ∈ S := by
        rcases qp.dvd_mul.mp (qs.trans supply) with h | h
        · rcases qp.dvd_mul.mp h with h2 | hodd
          · exact (q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow h2))).elim
          · exact (qc hodd).elim
        · obtain ⟨v,hv,qv⟩ := (qp.prime.dvd_finsetProd_iff id).mp h
          exact ((Nat.prime_dvd_prime_iff_eq qp (primes v hv).1).mp qv).symm ▸ hv
      exact ⟨q,qsupport,ne,mixed⟩
    · left
      obtain ⟨q,qp,qs,qc⟩ := Nat.Prime.not_coprime_iff_dvd.mp cop
      have ne : q ≠ p := fun eq => (smalls p hp).2.2 (eq ▸ qc)
      exact ⟨q,Nat.mem_primeFactors.mpr ⟨qp,qc,c0⟩,ne,
        ((Nat.coprime_primes pp qp).mpr ne.symm).mul_dvd_of_dvd_of_dvd div qs⟩

/-- A squarefree support prime divides the shifts of at most one support member. -/
lemma sole_supplier {S : Finset ℕ} {q s t : ℕ} (hs : s ∈ S) (ht : t ∈ S)
    (qs : q ∣ 1+s) (qt : q ∣ 1+t) (sq : ¬ q^2 ∣ ∏ v ∈ S, (1+v)) : t = s := by
  by_contra ne
  have mem : t ∈ S.erase s := mem_erase.mpr ⟨ne,ht⟩
  apply sq
  rw [pow_two, ← Finset.mul_prod_erase S (fun v : ℕ => 1+v) hs]
  exact Nat.mul_dvd_mul qs (qt.trans (dvd_prod_of_mem (fun v : ℕ => 1+v) mem))

/-- The second squarefree child of a crossing lies outside the entire original chain. -/
lemma sibling_off_chain {S : Finset ℕ} {q r s L : ℕ} {g M : ℕ → ℕ}
    (unique : ∀ t ∈ S, q ∣ 1+t → t = s) (ne : q ≠ r) (out : s % 120 ≠ 103)
    (path : Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y % 120 = 103 ∧ x < y ∧ x ∣ 1+y)
      (g 0) r) (nodes : ∀ i ≤ L, g i ∈ S)
    (edges : ∀ i < L, g i%480=223 ∧ 1+g i=M i*g (i+1) ∧ (M i=128 ∨ M i=2048)) :
    ∀ i ≤ L, q ≠ g i := by
  intro i hi eq
  cases i with
  | zero =>
    rcases path.cases_head with same | ⟨v,edge,_⟩
    · exact ne (eq.trans same)
    · obtain ⟨mem,cls,_,div⟩ := edge
      have same := unique v mem (by simpa only [eq] using div)
      exact out (same ▸ cls)
  | succ i =>
    obtain ⟨cls,edge,_⟩ := edges i (by omega)
    have dvd : q ∣ 1+g i := by rw [eq,edge]; exact dvd_mul_left ..
    have same := unique (g i) (nodes i (by omega)) dvd
    have residue : g i % 120 = 103 := by omega
    exact out (same ▸ residue)

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
private lemma seven_table : ∀ (b₀ b₁ b₂ b₃ b₄ : Bool) (x₅ : ZMod 7),
    let m (b : Bool) : ZMod 7 := if b then 4 else 2
    let x₄ := m b₄ * x₅ - 1
    let x₃ := m b₃ * x₄ - 1
    let x₂ := m b₂ * x₃ - 1
    let x₁ := m b₁ * x₂ - 1
    let x₀ := m b₀ * x₁ - 1
    (x₀ ≠ 0 ∧ x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧ x₄ ≠ 0 ∧ x₅ ≠ 0 ∧ x₅ ≠ -1) →
    ((b₀ ≠ b₁ ∧ b₁ = b₂ ∧ b₂ ≠ b₃ ∧ b₃ ≠ b₄) ↔
      ((x₀ = 2 ∨ x₀ = 4) ∧ x₃ = 5 ∧ x₅ + 1 = x₀)) := by
  decide +kernel

private lemma seven_decode (b₀ b₁ b₂ b₃ b₄ : Bool) (x₀ x₁ x₂ x₃ x₄ x₅ : ZMod 7)
    (h₀ : (if b₀ then 4 else 2)*x₁-1 = x₀) (h₁ : (if b₁ then 4 else 2)*x₂-1 = x₁)
    (h₂ : (if b₂ then 4 else 2)*x₃-1 = x₂) (h₃ : (if b₃ then 4 else 2)*x₄-1 = x₃)
    (h₄ : (if b₄ then 4 else 2)*x₅-1 = x₄) :
    (x₀ ≠ 0 ∧ x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧ x₄ ≠ 0 ∧ x₅ ≠ 0 ∧ x₅ ≠ -1) →
    ((b₀ ≠ b₁ ∧ b₁ = b₂ ∧ b₂ ≠ b₃ ∧ b₃ ≠ b₄) ↔
      ((x₀ = 2 ∨ x₀ = 4) ∧ x₃ = 5 ∧ x₅ + 1 = x₀)) := by
  subst x₀
  subst x₁
  subst x₂
  subst x₃
  subst x₄
  exact seven_table b₀ b₁ b₂ b₃ b₄ x₅

/-- One further edge makes the reversal detectable from only three prime residues. -/
theorem reversal_iff_residues {g M : ℕ → ℕ} {L i : ℕ} (room : i+5 < L)
    (prime : ∀ j ≤ L, (g j).Prime)
    (edges : ∀ j < L, g j%480=223 ∧ 1+g j=M j*g (j+1) ∧ (M j=128 ∨ M j=2048)) :
    (M i ≠ M (i+1) ∧ M (i+1) = M (i+2) ∧ M (i+2) ≠ M (i+3) ∧ M (i+3) ≠ M (i+4)) ↔
      (((g i : ZMod 7) = 2 ∨ (g i : ZMod 7) = 4) ∧ (g (i+3) : ZMod 7) = 5 ∧
        (g (i+5) : ZMod 7) + 1 = (g i : ZMod 7)) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let bit (k : ℕ) := decide (M (i+k) = 2048)
  let x (k : ℕ) : ZMod 7 := g (i+k)
  have low (k : ℕ) (hk : k ≤ 5) := (edges (i+k) (by omega)).2.2
  have castM (k : ℕ) (hk : k ≤ 5) :
      (M (i+k) : ZMod 7) = (if bit k then 4 else 2) := by
    rcases low k hk with h|h <;> simp [bit,h] <;> decide
  have eqn (k : ℕ) (hk : k ≤ 5) :
      1 + x k = (M (i+k) : ZMod 7) * x (k+1) := by
    simpa only [x,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.add_assoc] using
      congrArg (Nat.cast : ℕ → ZMod 7) (edges (i+k) (by omega)).2.1
  have back (k : ℕ) (hk : k ≤ 5) :
      (if bit k then 4 else 2)*x (k+1)-1 = x k := by
    have h := eqn k hk
    rw [castM k hk] at h
    linear_combination -h
  have nz (k : ℕ) (hk : k ≤ 6) : x k ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff (g (i+k)) 7).mp hz
    have e := ((prime (i+k) (by omega)).dvd_iff_eq (by decide : 7 ≠ 1)).mp hd
    by_cases inside : i+k < L
    · have := (edges (i+k) inside).1
      omega
    · have six : k = 6 := by omega
      subst k
      obtain ⟨res,link,hm⟩ := edges (i+5) room
      change 1+g (i+5) = M (i+5)*g (i+6) at link
      have endpoint : g (i+6) = 7 := by omega
      rcases hm with m|m <;> rw [m,endpoint] at link <;> omega
  have last : x 5 ≠ -1 := by
    have h := eqn 5 (by decide)
    have hm : (M (i+5) : ZMod 7) ≠ 0 := by rcases low 5 (by decide) with t|t <;> rw [t] <;> decide
    intro he
    rw [he,add_neg_cancel] at h
    exact (mul_ne_zero hm (nz 6 (by decide))) h.symm
  have eqBit (k l : ℕ) (hk : k ≤ 5) (hl : l ≤ 5) :
      bit k = bit l ↔ M (i+k) = M (i+l) := by
    rcases low k hk with h|h <;> rcases low l hl with t|t <;> simp [bit,h,t]
  have test := seven_decode (bit 0) (bit 1) (bit 2) (bit 3) (bit 4) (x 0) (x 1) (x 2)
    (x 3) (x 4) (x 5) (back 0 (by decide)) (back 1 (by decide)) (back 2 (by decide))
    (back 3 (by decide)) (back 4 (by decide))
    ⟨nz 0 (by decide),nz 1 (by decide),nz 2 (by decide),nz 3 (by decide),nz 4 (by decide),
      nz 5 (by decide),last⟩
  simpa only [ne_eq,eqBit 0 1 (by decide) (by decide),eqBit 1 2 (by decide) (by decide),
    eqBit 2 3 (by decide) (by decide),eqBit 3 4 (by decide) (by decide),x,Nat.add_zero] using test

theorem count_reversal_residues {g M : ℕ → ℕ} {L : ℕ}
    (prime : ∀ j ≤ L, (g j).Prime)
    (edges : ∀ j < L, g j%480=223 ∧ 1+g j=M j*g (j+1) ∧ (M j=128 ∨ M j=2048)) :
    ((range L).filter (fun i => i+4<L ∧ M i≠M (i+1) ∧ M (i+1)=M (i+2) ∧
      M (i+2)≠M (i+3) ∧ M (i+3)≠M (i+4))).card ≤
    ((range L).filter (fun i => i+5<L ∧ ((g i : ZMod 7)=2 ∨ (g i : ZMod 7)=4) ∧
      (g (i+3) : ZMod 7)=5 ∧ (g (i+5) : ZMod 7)+1=(g i : ZMod 7))).card + 1 := by
  let actual := (range L).filter (fun i => i+4<L ∧ M i≠M (i+1) ∧ M (i+1)=M (i+2) ∧
    M (i+2)≠M (i+3) ∧ M (i+3)≠M (i+4))
  let interior := (range L).filter (fun i => i+5<L ∧ ((g i : ZMod 7)=2 ∨ (g i : ZMod 7)=4) ∧
    (g (i+3) : ZMod 7)=5 ∧ (g (i+5) : ZMod 7)+1=(g i : ZMod 7))
  have incl : actual ⊆ interior ∪ {L-5} := by
    intro i hi
    obtain ⟨mem,size,word⟩ := mem_filter.mp hi
    by_cases room : i+5 < L
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,room,(reversal_iff_residues room prime edges).mp word⟩)
    · apply mem_union_right
      simp only [mem_singleton]
      omega
  calc
    actual.card ≤ (interior ∪ {L-5}).card := card_le_card incl
    _ ≤ interior.card + ({L-5} : Finset ℕ).card := card_union_le ..
    _ = interior.card + 1 := by simp

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro coreBranch squarefreeBranch c odd powerful
  obtain ⟨A,core⟩ := coreBranch c odd powerful
  obtain ⟨B,squarefree⟩ := squarefreeBranch c odd powerful
  let D := ∏ v ∈ c.primeFactors, (1+v^c.factorization v)
  refine ⟨max D (max A B) + 1,?_⟩
  intro a S b u a5 four subset primes balance L g M nodes edges
  by_cases zero : L = 0
  · subst L; simp
  have pos : 0 < L := Nat.pos_of_ne_zero zero
  by_cases small : g 0 ≤ D
  · have descend (i : ℕ) (hi : i ≤ L) : g i + i ≤ g 0 := by
      induction i with
      | zero => simp
      | succ i ih =>
        have prev := ih (by omega)
        have positive := (primes _ (nodes (i+1) hi)).1.two_le
        obtain ⟨_,eq,hm⟩ := edges i (by omega)
        rcases hm with hm|hm <;> rw [hm] at eq <;> omega
    have size := descend L le_rfl
    exact (card_filter_le ..).trans ((card_range L).le.trans
      ((show L ≤ g 0 by omega).trans (small.trans ((le_max_left ..).trans (Nat.le_add_right ..)))))
  · have cls : g 0 % 120 = 103 := by have := (edges 0 pos).1; omega
    obtain ⟨r,hr,ge,rr,path,terminal⟩ := boundary_vertex (nodes 0 (by omega)) cls
    have big : D < g 0 := Nat.lt_of_not_ge small
    obtain ⟨s,hs,out,lt,side⟩ := crossing (by omega : 0<a) odd primes balance hr rr
      (lt_of_lt_of_le big ge) terminal
    have sieve := count_reversal_residues (fun j hj => (primes _ (nodes j hj)).1) edges
    rcases side with ⟨q,hq,ne,div⟩ | ⟨cop,q,hq,ne,div⟩
    · have bound := core a S a5 four subset primes balance L g M nodes edges big r s q hr hs rr out
        path lt hq ne div
      exact sieve.trans (Nat.add_le_add_right (bound.trans ((le_max_left ..).trans (le_max_right ..))) 1)
    · have support (v : ℕ) (hv : v ∈ S) : v.Prime ∧ v ≠ 2 ∧ ¬v ∣ c := by
        have lower := (mem_Icc.mp (subset hv)).1
        exact ⟨(primes v hv).1, by omega,
          fun h => (primes v hv).2 (dvd_mul_of_dvd_right h _)⟩
      have product : (∏ v ∈ S, (1+v)) ∣ 2^(a+1)*c*(∏ v ∈ S, v) := by
        have scale : 2^(a+1)*c = 2*b := by dsimp [b]; rw [pow_succ]; ac_rfl
        rw [scale, ←balance]
        exact dvd_mul_left ..
      have sq : ¬ q^2 ∣ ∏ v ∈ S, (1+v) :=
        fun h => support_square_not_dvd support hq (h.trans product)
      have unique (t : ℕ) (ht : t ∈ S) (qt : q ∣ 1+t) : t = s :=
        sole_supplier hs ht ((dvd_mul_left q r).trans div) qt sq
      have disjoint := sibling_off_chain unique ne out path nodes edges
      have bound := squarefree a S a5 four subset primes balance L g M nodes edges big r s q hr hs rr
        out path lt cop hq ne div disjoint
      exact sieve.trans (Nat.add_le_add_right (bound.trans ((le_max_right ..).trans (le_max_right ..))) 1)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2
