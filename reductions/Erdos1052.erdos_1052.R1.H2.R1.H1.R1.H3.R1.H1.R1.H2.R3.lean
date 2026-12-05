import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2
-- Credit: @AlfredMelson
-- Uses note #203130

/-!
For e = v₃(n), take any two sets A and B of odd primes. If every q in A
divides 1+3^e and every r in B has r² dividing every q+1, then either all of A
or all of B consists of repeated primes of n. The one-pair implication was
proved by chrisneeley in desk note #203130.

Consequently a budget k for the repeated odd primes imposes a test on e.
For every B with more than k members, at most k odd prime factors q of 1+3^e
can satisfy r² | q+1 for all r in B. The test is finite: if there is a
violation, every r in B divides some q+1 for a prime factor q of 1+3^e.

The theorem feasible_obstructions uses Dirichlet's theorem twice. For every
budget and cutoff it constructs two disjoint sets of k+1 primes above the
cutoff, and an entire arithmetic progression on which the test fails. Every
exponent on that progression is 3 modulo twice the lcm of the 25 inherited
indices, so it passes all their exclusions (old_exclusions). This is a
statement about exponents, without an existence assumption on n.

H1 asks for a uniform bound on the repeated-prime count in the sifted family.
H2 asks for a bound on its simple-prime count for each fixed repeated-prime
budget. Joining these bounds gives a finite union of fixed-prime-count families
by Subbarao and Warren's finiteness theorem.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

-- Core implication from desk note #203130; used as stated by its author.
theorem pair_forcing {n d q r : ℕ} {S : Finset ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3 : 3 ∈ S)
    (hq : q.Prime) (hq2 : q ≠ 2)
    (hr : r.Prime) (hr2 : r ≠ 2)
    (hseed : q ∣ 1 + 3 ^ d) (hsquare : r ^ 2 ∣ 1 + q)
    (ha : n.factorization 3 % (2*d) = d) : q ∈ S ∨ r ∈ S := by
  by_cases hqS : q ∈ S
  · exact Or.inl hqS
  apply Or.inr
  have hzn : 3 ∣ n :=
    (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hs 3).mp h3).2.2
  have hzpf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hzn, hu.2.ne'⟩
  have hqsrc : q ∣ 1 + 3 ^ n.factorization 3 :=
    hseed.trans (one_add_pow_dvd_of_odd_mul ha)
  have hqn := dvd_of_dvd_two_mul (cop2 hq hq2) (dvd_two_mul_of_src hu hzpf hqsrc)
  have hqpf := Nat.mem_primeFactors.mpr ⟨hq, hqn, hu.2.ne'⟩
  have hsimple : n.factorization q = 1 := by
    have hpos := hq.factorization_pos_of_dvd hu.2.ne' hqn
    have hlt : ¬ 2 ≤ n.factorization q := fun hge =>
      hqS ((hs q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hu.2.ne').mpr hge⟩)
    omega
  have hrs : r ^ 2 ∣ 2*n :=
    dvd_two_mul_of_src hu hqpf (by simpa [hsimple] using hsquare)
  exact (hs r).mpr ⟨hr, hr2, dvd_of_dvd_two_mul ((cop2 hr hr2).pow_left _) hrs⟩


theorem all_sources_or_all_successors {n d : ℕ} {S A B : Finset ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h3 : 3∈S)
    (a : ∀ q∈A, q.Prime ∧ q≠2 ∧ q∣1+3^d)
    (b : ∀ r∈B, r.Prime ∧ r≠2) (cross : ∀ q∈A, ∀ r∈B, r^2∣1+q)
    (e : n.factorization 3 % (2*d) = d) : A⊆S ∨ B⊆S := by
  by_cases ha : A⊆S
  · exact Or.inl ha
  · obtain ⟨q,hq,hout⟩ := Finset.not_subset.mp ha
    refine Or.inr fun r hr => ?_
    obtain ⟨hq1,hq2,hqd⟩ := a q hq
    obtain ⟨hr1,hr2⟩ := b r hr
    exact (pair_forcing hu hs h3 hq1 hq2 hr1 hr2 hqd (cross q hq r hr) e).resolve_left hout

theorem successor_set (k H : ℕ) : ∃ (B : Finset ℕ) (L : ℕ),
    B.card=k ∧ (L ≡ 1 [MOD 21371725828252800]) ∧ ∀ q∈B, q.Prime ∧ H<q ∧ q^2∣L := by
  induction k with
  | zero => exact ⟨∅,1,by simp,Nat.ModEq.refl _,by simp⟩
  | succ k ih =>
    obtain ⟨B,L,hB,hL,h⟩ := ih
    obtain ⟨q,hq,pr,hres⟩ := Nat.forall_exists_prime_gt_and_modEq (max H (B.sup id))
      (q:=21371725828252800) (a:=1) (by decide) (by decide)
    have fresh : q∉B := fun hqB => by have hh : q ≤ B.sup id := Finset.le_sup (f:=id) hqB; omega
    refine ⟨insert q B,L*q^2,by rw [Finset.card_insert_of_notMem fresh,hB], ?_, ?_⟩
    · simpa using hL.mul (hres.pow 2)
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl|hr
      · exact ⟨pr,by omega,dvd_mul_left _ _⟩
      · obtain ⟨p,hH,hd⟩ := h r hr
        exact ⟨p,hH,hd.trans (dvd_mul_right _ _)⟩

theorem fresh_source {L : ℕ} (hL : L ≡ 1 [MOD 21371725828252800]) (B : ℕ) :
    ∃ r : ℕ, B<r ∧ r.Prime ∧ (r ≡ 283 [MOD 21371725828252800]) ∧ L∣r+1 := by
  have hmod : L%21371725828252800=1 := hL
  have hpos : 0<L := by have := Nat.mod_le L 21371725828252800; omega
  let R := 284*L-1
  have hR : R ≡ 283 [MOD 21371725828252800] := by
    change R%21371725828252800=283
    have eq := Nat.mod_add_div L 21371725828252800
    dsimp [R]; omega
  have hC : R.Coprime 21371725828252800 := by
    change R.gcd 21371725828252800=1
    rw [Nat.gcd_comm, Nat.gcd_rec 21371725828252800 R]
    rw [show R%21371725828252800=283 from hR]
    decide
  have hM : R.Coprime L := by
    by_contra hc
    obtain ⟨q,hq,hd,hl⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    apply hq.not_dvd_one
    apply (Nat.dvd_add_iff_right hd).mpr
    have eq : R+1=284*L := by dsimp [R]; omega
    rw [eq]; exact hl.trans (dvd_mul_left _ _)
  obtain ⟨r,hB,hr,eq⟩ := Nat.forall_exists_prime_gt_and_modEq B
    (q:=21371725828252800*L) (a:=R) (by positivity) (Nat.coprime_mul_iff_right.mpr ⟨hC,hM⟩)
  refine ⟨r,hB,hr,(eq.of_dvd (dvd_mul_right 21371725828252800 L)).trans hR, ?_⟩
  apply Nat.modEq_zero_iff_dvd.mp
  have hh := (eq.of_dvd (dvd_mul_left L 21371725828252800)).add_right 1
  exact hh.trans (Nat.modEq_zero_iff_dvd.mpr (show L∣R+1 by
    rw [show R+1=284*L by dsimp [R]; omega]; exact dvd_mul_left _ _))

theorem half_seed {r : ℕ} (pr : r.Prime) (hres : r ≡ 283 [MOD 21371725828252800]) : r∣1+3^(r/2) := by
  let _ : Fact r.Prime := ⟨pr⟩
  have h4 : r%4=3 := hres.of_dvd (by decide : 4∣21371725828252800)
  have h3 : r%3=1 := hres.of_dvd (by decide : 3∣21371725828252800)
  have hsym : legendreSym r 3 = -1 := by
    have qr := legendreSym.quadratic_reciprocity_three_mod_four (p:=r) (q:=3) h4 (by decide)
    have hr3 : legendreSym 3 r = 1 := by
      rw [legendreSym.mod 3 (r:ℤ)]
      have e : (r:ℤ)%3=1 := by exact_mod_cast h3
      change legendreSym 3 ((r:ℤ)%3) = 1
      rw [e]; simp
    rw [hr3] at qr
    change (1:ℤ) = -legendreSym r 3 at qr
    omega
  have hp := legendreSym.eq_pow r (3:ℤ)
  rw [hsym] at hp
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast at hp ⊢
  rw [←hp]; simp

theorem odd_lift {r d w : ℕ} (hd : r∣1+3^d) (hw : Odd w) : r∣1+3^(d*w) := by
  have t := hw.nat_add_dvd_pow_add_pow (3^d) 1
  rw [one_pow,←pow_mul] at t
  exact hd.trans (by simpa only [add_comm] using t)

theorem source_set (k H : ℕ) {L : ℕ} (hL : L ≡ 1 [MOD 21371725828252800]) :
    ∃ (A : Finset ℕ) (u : ℕ), A.card=k ∧ (u ≡ 1 [MOD 3561954304708800]) ∧
      ∀ r∈A, r.Prime ∧ H<r ∧ L∣r+1 ∧ r∣1+3^(3*u) := by
  induction k with
  | zero => exact ⟨∅,1,by simp,Nat.ModEq.refl _,by simp⟩
  | succ k ih =>
    obtain ⟨A,u,hA,hu,h⟩ := ih
    obtain ⟨r,hr,pr,res,hLr⟩ := fresh_source hL (max H (A.sup id))
    have fresh : r∉A := fun hmem => by have hh : r ≤ A.sup id := Finset.le_sup (f:=id) hmem; omega
    have hrmod : r%21371725828252800=283 := res
    have hrrep := Nat.mod_add_div r 21371725828252800
    let w := 1439938974243983*(r/6)
    have div6 : r/6 ≡ 47 [MOD 3561954304708800] := by change r/6 % 3561954304708800=47; omega
    have wmod : w ≡ 1 [MOD 3561954304708800] :=
      (div6.mul_left 1439938974243983).trans (by decide : 1439938974243983*47 ≡ 1 [MOD 3561954304708800])
    have wod : Odd w := Nat.odd_iff.mpr (wmod.of_dvd (by decide : 2∣3561954304708800))
    have uod : Odd u := Nat.odd_iff.mpr (hu.of_dvd (by decide : 2∣3561954304708800))
    refine ⟨insert r A,u*w,by rw [Finset.card_insert_of_notMem fresh,hA],by simpa using hu.mul wmod, ?_⟩
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl|hs
    · refine ⟨pr,by omega,hLr,?_⟩
      have half : s/2=3*(s/6) := by omega
      have e : 3*(u*w)=(s/2)*(1439938974243983*u) := by dsimp [w]; rw [half]; ring
      rw [e]
      exact odd_lift (half_seed pr res) ((by decide : Odd 1439938974243983).mul uod)
    · obtain ⟨hp,hH,hd,hq⟩ := h s hs
      exact ⟨hp,hH,hd,by rw [←Nat.mul_assoc]; exact odd_lift hq wod⟩

theorem source_count {n : ℕ} {S : Finset ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : 3∈S)
    (k : ℕ) (hk : S.card≤k) (B : Finset ℕ)
    (hb : ∀ r∈B, r.Prime ∧ r≠2) (hB : k<B.card) :
    ((1+3^(n.factorization 3)).primeFactors.filter
      (fun q => q≠2 ∧ ∀ r∈B, r^2∣1+q)).card ≤ k := by
  let e := n.factorization 3
  let A := (1+3^e).primeFactors.filter (fun q => q≠2 ∧ ∀ r∈B, r^2∣1+q)
  have epos : 0<e := by
    have sq := ((hs 3).mp h3).2.2
    exact Nat.prime_three.factorization_pos_of_dvd hu.2.ne' ((dvd_pow_self 3 two_ne_zero).trans sq)
  have hA : ∀ q∈A, q.Prime ∧ q≠2 ∧ q∣1+3^e := by
    intro q hq
    obtain ⟨hf,hn,_⟩ := Finset.mem_filter.mp hq
    exact ⟨Nat.prime_of_mem_primeFactors hf,hn,Nat.dvd_of_mem_primeFactors hf⟩
  have both := all_sources_or_all_successors hu hs h3 hA hb
    (fun q hq => (Finset.mem_filter.mp hq).2.2) (Nat.mod_eq_of_lt (by omega : e<2*e))
  rcases both with ha|hb
  · exact (Finset.card_le_card ha).trans hk
  · have := Finset.card_le_card hb; omega

theorem feasible_obstructions (k H : ℕ) :
    ∃ (d : ℕ) (A B : Finset ℕ), 0<d ∧ (d ≡ 3 [MOD 3561954304708800]) ∧
      A.card=k+1 ∧ B.card=k+1 ∧ Disjoint A B ∧
      (∀ r∈B, r.Prime ∧ max H 2<r) ∧
      (∀ t : ℕ, let e := d*(1+2*3561954304708800*t)
        (e ≡ 3 [MOD 3561954304708800]) ∧ (∀ q∈A, q.Prime ∧ max H 2<q ∧ q∣1+3^e) ∧
        A ⊆ (1+3^e).primeFactors.filter (fun q => q≠2 ∧ ∀ r∈B, r^2∣1+q)) := by
  obtain ⟨B,L,hB,hL,hb⟩ := successor_set (k+1) (max H 2)
  obtain ⟨A,u,hA,hum,ha⟩ := source_set (k+1) (max (max H 2) (B.sup id)) hL
  have hu : u%3561954304708800=1 := hum
  have hd : 0<3*u := by have := Nat.mod_le u 3561954304708800; omega
  have hdres : 3*u ≡ 3 [MOD 3561954304708800] := by simpa using hum.mul_left 3
  refine ⟨3*u,A,B,hd,hdres,hA,hB,Finset.disjoint_left.mpr ?_,fun r hr => ⟨(hb r hr).1,(hb r hr).2.1⟩,?_⟩
  · intro q hqA hqB
    have big := (ha q hqA).2.1
    have sm : q≤B.sup id := Finset.le_sup (f:=id) hqB
    omega
  · intro t
    let w := 1+2*3561954304708800*t
    have hw : Odd w := ⟨3561954304708800*t,by dsimp [w]; ring⟩
    have hwmod : w ≡ 1 [MOD 3561954304708800] := by change (1+2*3561954304708800*t)%3561954304708800=1; omega
    have hq' : ∀ q∈A, q.Prime ∧ max H 2<q ∧ q∣1+3^(3*u*w) := by
      intro q hq
      obtain ⟨pr,hgt,_,hdq⟩ := ha q hq
      exact ⟨pr,by omega,odd_lift hdq hw⟩
    refine ⟨by simpa using hdres.mul hwmod,hq',?_⟩
    intro q hq
    obtain ⟨pr,hgt,hdiv⟩ := hq' q hq
    refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,hdiv,by positivity⟩,by omega,?_⟩
    intro r hr
    exact ((hb r hr).2.2).trans (by simpa [add_comm] using (ha q hq).2.2.1)

theorem old_exclusions {e : ℕ} (he : e ≡ 3 [MOD 3561954304708800]) :
    ∀ d∈([6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39]:List ℕ),
      e%(2*d)≠d := by
  have tab : ∀ d∈([6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39]:List ℕ),
      3<d ∧ 2*d∣3561954304708800 := by decide
  intro d hd
  obtain ⟨hgt,hdiv⟩ := tab d hd
  have h := he.of_dvd hdiv
  change e%(2*d)=3%(2*d) at h
  rw [Nat.mod_eq_of_lt (by omega : 3<2*d)] at h
  omega

/-- Uniform repeated-prime budget on the surviving exponents. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (∀ B : Finset ℕ, (∀ r∈B, r.Prime ∧ r≠2) → S.card<B.card →
      ((1+3^(n.factorization 3)).primeFactors.filter
        (fun q => q≠2 ∧ ∀ r∈B, r^2∣1+q)).card ≤ S.card) →
    S.card ≤ K

/-- Uniform simple-prime budget within each fixed repeated-prime budget. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ J : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    S.card≤k →
    (∀ B : Finset ℕ, (∀ r∈B, r.Prime ∧ r≠2) → k<B.card →
      ((1+3^(n.factorization 3)).primeFactors.filter
        (fun q => q≠2 ∧ ∀ r∈B, r^2∣1+q)).card ≤ k) →
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1)).card ≤ J

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  rintro ⟨K,hK⟩ pointwise
  obtain ⟨J,hJ⟩ := pointwise K
  let V := ⋃ c ∈ Set.Iic (K+J+1), {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card=c}
  have finite : V.Finite := (Set.finite_Iic _).biUnion
    fun c _ => OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors c
  obtain ⟨A,upper⟩ := (finite.image (padicValNat 2)).bddAbove
  refine ⟨A,fun n hn S hs hc hna h3 he h5 h7 => ?_⟩
  have reps := hK n hn S hs hc hna h3 he h5 h7 (source_count hn hs h3 S.card le_rfl)
  have simple := hJ n hn S hs hc hna h3 he h5 h7 reps (source_count hn hs h3 K reps)
  let T := (n.primeFactors.erase 2).filter (fun p => n.factorization p=1)
  have cover : n.primeFactors ⊆ insert 2 (S∪T) := by
    intro p hp
    by_cases h2 : p=2
    · exact h2 ▸ Finset.mem_insert_self _ _
    apply Finset.mem_insert_of_mem
    by_cases hrep : p∈S
    · exact Finset.mem_union_left T hrep
    apply Finset.mem_union_right S
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,hp⟩,?_⟩
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    by_contra hne
    exact hrep ((hs p).mpr ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have hcard : n.primeFactors.card ≤ K+J+1 := calc
    n.primeFactors.card ≤ (insert 2 (S∪T)).card := Finset.card_le_card cover
    _ ≤ (S∪T).card+1 := Finset.card_insert_le _ _
    _ ≤ S.card+T.card+1 := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ K+J+1 := Nat.add_le_add_right (Nat.add_le_add reps simple) _
  apply upper
  apply Set.mem_image_of_mem
  exact Set.mem_iUnion₂.mpr ⟨n.primeFactors.card,hcard,hn,rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R3
