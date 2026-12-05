import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Finset.Max

/-!
A fork consists of a prime r dividing p+1 and a larger prime s in the
same support dividing p+1. We separate the immediate parents p by the
parity of the exponent of 2 in p+1. For even exponents the number of
possible parents is uniformly bounded in terms of the odd core c.
At these parents the remaining question concerns the prime factors of
one integer p+1 at a time. For odd exponents we retain the fork test.

The valuation accounting uses the fixed-prime budget of the parent
reduction (PR #42311). The modulo-three sieve for even exponents also
appears in the sibling reduction merged in PR #51619 (desk note #228896). The contribution
here is to apply the sieve at the immediate parent of the Mersenne
fork, keep an explicit uniform bound on exceptional parents, and pass
from that bound to a local successor-factor question. If J bounds the
odd-exponent forks, B bounds the even-exponent parents, and L bounds
the number of Mersenne factors of one of their successors, the original
count is at most J + B*L.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R2

open scoped Classical

/-- Bound the Mersenne factors of one successor with even 2-adic valuation. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
      ∀ p ∈ S, (1+p).factorization 2 % 2 = 0 →
        ((1+p).primeFactors.filter (fun r => ordCompl[2] (1+r) = 1)).card ≤ K

/-- Count smaller Mersenne children of parents with odd successor valuation. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
      (S.filter (fun r =>
        (∃ p ∈ S, (1+p).factorization 2 % 2 = 1 ∧ r ∣ 1+p ∧
          ∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧ ordCompl[2] (1+r) = 1)).card ≤ K

theorem residue_two_factor (n : ℕ) (hn : n % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  induction n using induction_on_primes with
  | zero | one => omega
  | prime_mul p a hp ih =>
    by_cases hp2 : p % 3 = 2
    · exact ⟨p, hp, dvd_mul_right p a, hp2⟩
    have hp1 : p % 3 = 1 := by
      by_contra hn1
      have hp0 : p % 3 = 0 := by omega
      rw [Nat.mul_mod, hp0] at hn
      simp at hn
    rw [Nat.mul_mod, hp1, one_mul, Nat.mod_mod] at hn
    obtain ⟨q, hq, hqa, hqr⟩ := ih hn
    exact ⟨q, hq, hqa.trans (dvd_mul_left a p), hqr⟩

theorem even_shift_witness {p : ℕ} (hp : p % 3 = 1)
    (heven : (1+p).factorization 2 % 2 = 0) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q % 3 = 2 ∧ q ∣ 1+p := by
  let k := (1+p).factorization 2 / 2
  have hk : (1+p).factorization 2 = 2*k := by dsimp [k]; omega
  have htwo : (2^(2*k)) % 3 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    simp
  have hfac : 2 ^ ((1+p).factorization 2) * ordCompl[2] (1+p) = 1+p :=
    Nat.ordProj_mul_ordCompl_eq_self _ _
  have hr : (2^(2*k) * ordCompl[2] (1+p)) % 3 = 2 := by
    rw [← hk,hfac]
    omega
  rw [Nat.mul_mod, htwo, one_mul, Nat.mod_mod] at hr
  obtain ⟨q,hq,hd,hres⟩ := residue_two_factor _ hr
  have hne : q ≠ 2 := fun h =>
    Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+p ≠ 0) (h ▸ hd)
  exact ⟨q,hq,hne,hres,hd.trans (Nat.ordCompl_dvd _ _)⟩

/- The two valuation and support arguments below are from the parent reduction by @KoaOkano. -/
/-- Each odd prime pays once for every simple prime whose successor it divides. -/
theorem shift_budget {c a : ℕ} {S : Finset ℕ} (hc : 0 < c)
    (hp : ∀ r ∈ S, r.Prime)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p))
    {g : ℕ} (hg : g.Prime) (h2 : g ≠ 2) :
    (S.filter (fun r => g ∣ 1+r)).card ≤ c.factorization g + (if g ∈ S then 1 else 0) := by
  classical
  have hn : ∀ p : ℕ, 1+p ≠ 0 := by omega
  have hprod : (∏ p ∈ S, (1+p)) ∣ (2*(2^a*c))*(∏ p ∈ S, p) := by
    rw [← hbal]
    exact dvd_mul_left _ _
  have hpos : 0 < ∏ r ∈ S, r := Finset.prod_pos (fun r h => (hp r h).pos)
  have hd := (Nat.factorization_le_iff_dvd
    (Finset.prod_ne_zero_iff.mpr (fun r _ => hn r)) (by positivity)).2 hprod g
  rw [Nat.factorization_prod (fun r _ => hn r), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by positivity) hpos.ne', Finsupp.add_apply,
    Nat.factorization_mul (by decide : 2 ≠ 0) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hc.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h2, OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3.support_val hp] at hd
  simp only [zero_add] at hd
  refine (show (S.filter (fun r => g ∣ 1+r)).card ≤ ∑ r ∈ S, (1+r).factorization g from ?_).trans hd
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro r hr
  split_ifs with h
  · exact hg.factorization_pos_of_dvd (hn r) h
  · exact Nat.zero_le _

/-- Every odd divisor of a simple shift comes from the core or the simple support. -/
theorem shift_prime_support {c a r g : ℕ} {S : Finset ℕ}
    (hp : ∀ q ∈ S, q.Prime)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p))
    (hr : r ∈ S) (hg : g.Prime) (h2 : g ≠ 2) (hd : g ∣ 1+r) : g ∣ c ∨ g ∈ S := by
  have h := hd.trans (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) hr)
  have h' := dvd_mul_of_dvd_right h (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))
  rw [hbal] at h'
  have ng : ¬ g ∣ 2 := fun d => h2 ((Nat.prime_dvd_prime_iff_eq hg Nat.prime_two).mp d)
  rcases hg.dvd_mul.mp h' with hleft | hright
  · exact Or.inl ((hg.dvd_mul.mp ((hg.dvd_mul.mp hleft).resolve_left ng)).resolve_left
      (fun h => ng (hg.dvd_of_dvd_pow h)))
  · obtain ⟨x,hx,hgx⟩ := (hg.prime.dvd_finsetProd_iff _).mp hright
    exact Or.inr (((Nat.prime_dvd_prime_iff_eq hg (hp x hx)).mp hgx).symm ▸ hx)

/-- Even valuations of shifted simple primes have bounded total frequency for each fixed core.
The support and valuation bounds are those of the enclosing reduction by @KoaOkano.
The modulus-three witness follows the sieve of @ayutaz (note 228896). -/
theorem even_parent_budget {a c : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    (S.filter (fun p => (1+p).factorization 2 % 2 = 0)).card ≤
      4 + (∑ q ∈ c.primeFactors, (c.factorization q + 1)) + 2*(c.factorization 3+1) := by
  classical
  let C := c.primeFactors.erase 2
  let B := S.filter (fun p => 3 ∣ 1+p)
  let fiber := fun q : ℕ => if q = 2 then (∅ : Finset ℕ) else S.filter (fun p => q ∣ 1+p)
  have hpS : ∀ p ∈ S, p.Prime := fun p h => (hp p h).1
  have budget {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) :=
    shift_budget hc.pos hpS hbal hq h2
  have bsize : B.card ≤ c.factorization 3+1 := by
    have h := budget Nat.prime_three (by decide : 3 ≠ 2)
    change B.card ≤ _ at h
    split_ifs at h <;> omega
  have csize : (C.biUnion fiber).card ≤ ∑ q ∈ c.primeFactors, (c.factorization q+1) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.erase_subset 2 c.primeFactors)))
    intro q hq
    obtain ⟨h2, hq'⟩ := Finset.mem_erase.mp hq
    have h := budget (Nat.prime_of_mem_primeFactors hq') h2
    simp only [fiber, if_neg h2]
    split_ifs at h <;> omega
  have bsupply : (B.biUnion fiber).card ≤ B.card := by
    calc
      _ ≤ ∑ q ∈ B, (fiber q).card := Finset.card_biUnion_le
      _ ≤ ∑ q ∈ B, 1 := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hqS, hq3⟩ := Finset.mem_filter.mp hq
        by_cases hq2 : q = 2
        · simp [fiber, hq2]
        simp only [fiber, if_neg hq2]
        have h := budget (hp q hqS).1 hq2
        have hqc : ¬q ∣ c := fun d => (hp q hqS).2 (dvd_mul_of_dvd_right d _)
        rw [Nat.factorization_eq_zero_of_not_dvd hqc, if_pos hqS] at h
        exact h
      _ = B.card := by simp
  have cover : S.filter (fun p => (1+p).factorization 2 % 2 = 0) ⊆
      Finset.range 4 ∪ C.biUnion fiber ∪ B.biUnion fiber ∪ B := by
    intro p hm
    obtain ⟨hp', he⟩ := Finset.mem_filter.mp hm
    by_cases ps : p < 4
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_range.mpr ps)))
    by_cases hb : 3 ∣ 1+p
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp',hb⟩)
    have hnot3 : ¬ 3 ∣ p := fun hd => by
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p hp').1).mp hd
      omega
    have hmod : p % 3 = 1 := by omega
    obtain ⟨q, hqp, hq2, hq3, hd⟩ := even_shift_witness hmod he
    have hf : p ∈ fiber q := by
      simpa only [fiber, if_neg hq2] using (Finset.mem_filter.mpr ⟨hp', hd⟩ : p ∈ S.filter (fun j => q ∣ 1+j))
    rcases shift_prime_support hpS hbal hp' hqp hq2 hd with hqc | hqS
    · have hqC : q ∈ C := Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqp,hqc,hc.pos.ne'⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,hqC,hf⟩)))
    · have hqB : q ∈ B := Finset.mem_filter.mpr ⟨hqS, by omega⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨q,hqB,hf⟩))
  have h0 := Finset.card_le_card cover
  have h1 := Finset.card_union_le (Finset.range 4) (C.biUnion fiber)
  have h2 := Finset.card_union_le (Finset.range 4 ∪ C.biUnion fiber) (B.biUnion fiber)
  have h3 := Finset.card_union_le (Finset.range 4 ∪ C.biUnion fiber ∪ B.biUnion fiber) B
  rw [Finset.card_range] at h1
  omega

/-- At one parent, every Mersenne divisor outside the fixed core except possibly the
largest child in the simple support contributes to the original fork count. -/
theorem local_factor_bound_of_fork_bound {c p K : ℕ} {S : Finset ℕ}
    (hc : c ≠ 0) (hp : p ∈ S)
    (support : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+p → q ∣ c ∨ q ∈ S)
    (hK : (S.filter (fun r =>
      (∃ t ∈ S, r ∣ 1+t ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+t) ∧
      ordCompl[2] (1+r) = 1)).card ≤ K) :
    ((1+p).primeFactors.filter (fun r => ordCompl[2] (1+r) = 1)).card ≤
      K + c.primeFactors.card + 1 := by
  classical
  let D := S.filter (fun q => q ∣ 1+p)
  let m := if h : D.Nonempty then D.max' h else 0
  let B := S.filter (fun r =>
    (∃ t ∈ S, r ∣ 1+t ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+t) ∧
    ordCompl[2] (1+r) = 1)
  have sub : (1+p).primeFactors.filter (fun r => ordCompl[2] (1+r) = 1) ⊆
      insert m (B ∪ c.primeFactors) := by
    intro r hr
    obtain ⟨hf, hm⟩ := Finset.mem_filter.mp hr
    obtain ⟨prime, hd, _⟩ := Nat.mem_primeFactors.mp hf
    by_cases h2 : r = 2
    · subst r
      have hthree : ordCompl[2] (1+2) ≠ 1 := by
        rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 1 + 2)]
        decide
      exact (hthree hm).elim
    by_cases he : r = m
    · exact Finset.mem_insert.mpr (Or.inl he)
    apply Finset.mem_insert_of_mem
    rcases support r prime h2 hd with hcore | hS
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨prime,hcore,hc⟩)
    have hrD : r ∈ D := Finset.mem_filter.mpr ⟨hS,hd⟩
    have hD : D.Nonempty := ⟨r,hrD⟩
    have eqm : m = D.max' hD := dif_pos hD
    have hmD : m ∈ D := eqm ▸ D.max'_mem hD
    obtain ⟨hmS, hmd⟩ := Finset.mem_filter.mp hmD
    have hlt : r < m := lt_of_le_of_ne (eqm ▸ D.le_max' r hrD) he
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨hS,⟨p,hp,hd,m,hmS,hlt,hmd⟩,hm⟩)
  have hb : B.card ≤ K := hK
  have h₀ := Finset.card_le_card sub
  have h₂ := Finset.card_insert_le m (B ∪ c.primeFactors)
  have h₃ := Finset.card_union_le B c.primeFactors
  omega

/-- Each subproblem also follows from the original uniform fork bound. -/
theorem hypotheses_necessary
    (bound : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3.H1) : H1 ∧ H2 := by
  classical
  constructor
  · intro c hc powerful
    obtain ⟨K,hK⟩ := bound c hc powerful
    refine ⟨K + c.primeFactors.card + 1, ?_⟩
    intro a S
    dsimp only
    intro ha hcard hI hp hbal p hpS _
    apply local_factor_bound_of_fork_bound hc.pos.ne' hpS
    · exact fun q hq h2 hd => shift_prime_support (fun r hr => (hp r hr).1) hbal hpS hq h2 hd
    · exact hK a S ha hcard hI hp hbal
  · intro c hc powerful
    obtain ⟨K,hK⟩ := bound c hc powerful
    refine ⟨K, ?_⟩
    intro a S
    dsimp only
    intro ha hcard hI hp hbal
    refine (Finset.card_le_card ?_).trans (hK a S ha hcard hI hp hbal)
    intro r hr
    obtain ⟨hrS,⟨p,hpS,_,hd,hs⟩,hm⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hrS,⟨p,hpS,hd,hs⟩,hm⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3.H1 := by
  classical
  intro everyParent regular c hc powerful
  obtain ⟨L,hL⟩ := everyParent c hc powerful
  obtain ⟨J,hJ⟩ := regular c hc powerful
  let B := 4 + (∑ q ∈ c.primeFactors, (c.factorization q + 1)) + 2 * (c.factorization 3 + 1)
  refine ⟨J + B * L, ?_⟩
  intro a S
  dsimp only
  intro ha hcard hI hp hbal
  let E := S.filter (fun p => (1+p).factorization 2 % 2 = 0)
  let F := fun p : ℕ => (1+p).primeFactors.filter (fun r => ordCompl[2] (1+r) = 1)
  let R := S.filter (fun r =>
    (∃ p ∈ S, (1+p).factorization 2 % 2 = 1 ∧ r ∣ 1+p ∧
      ∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧ ordCompl[2] (1+r) = 1)
  have hE : E.card ≤ B := even_parent_budget hc hp hbal
  have per : ∀ p ∈ E, (F p).card ≤ L := by
    intro p he
    obtain ⟨hm,heven⟩ := Finset.mem_filter.mp he
    exact hL a S ha hcard hI hp hbal p hm heven
  have hR : R.card ≤ J := hJ a S ha hcard hI hp hbal
  have cover : S.filter (fun r =>
      (∃ p ∈ S, r ∣ 1+p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧
        ordCompl[2] (1+r) = 1) ⊆ R ∪ E.biUnion F := by
    intro r hr
    obtain ⟨hrS,⟨p,hpS,hd,hs⟩,hm⟩ := Finset.mem_filter.mp hr
    by_cases even : (1+p).factorization 2 % 2 = 0
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      exact ⟨p,Finset.mem_filter.mpr ⟨hpS,even⟩,
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hp r hrS).1,hd,by omega⟩,hm⟩⟩
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨hrS,⟨p,hpS,by omega,hd,hs⟩,hm⟩
  refine (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans ?_)
  apply Nat.add_le_add hR
  calc
    (E.biUnion F).card ≤ ∑ p ∈ E, (F p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ E, L := Finset.sum_le_sum per
    _ = E.card * L := by simp
    _ ≤ B * L := Nat.mul_le_mul_right L hE

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R2
