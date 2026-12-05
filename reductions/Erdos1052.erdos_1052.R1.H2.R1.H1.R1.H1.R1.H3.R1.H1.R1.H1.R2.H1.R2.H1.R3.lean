import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R2.H1.R2.H1.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R2.H1.R2.H1
-- Credit: @ledester

/-!
For a binary-source largest prime P, the binary exponent is at most cubic in
the binary logarithm of P. The argument charges prime-power factors along an
injective choice of divisibility edges and counts the 2,3-smooth successors.
In P+1 the power of 2 is at most four, and every prime above 3 occurs at most
once. The two outstanding bounds concern the exponent of 3 and the size of
the ordinary prime divisors of P+1. Together they give a uniform first hit.

The product identity is due to @adammcarter. The child injection and terminal
encoding build on @strantalis's parent reduction. The mod-eight obstruction
is reused from Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R3.H2.R2.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2_H1_R3

open Finset
namespace UnitaryForest

/-- An injective choice of child charges each edge once.
The input weight is an integral prime-power contribution, typically
the power of two dividing the successor of each simple odd prime. -/
theorem forestProductBound
    (s internal : Finset ℕ) (child potential weight : ℕ → ℕ) (bound c : ℕ)
    (inside : internal ⊆ s)
    (inj : Set.InjOn child internal)
    (children : ∀ i ∈ internal, child i ∈ s)
    (positive : ∀ p ∈ s, 0 < potential p)
    (capacity : ∀ p ∈ s, potential p ≤ bound)
    (edge : ∀ p ∈ internal, weight p * potential (child p) ≤ potential p)
    (terminal : ∀ p ∈ s \ internal, weight p ≤ c * potential p) :
    ∏ p ∈ s, weight p ≤ (c * bound) ^ (s \ internal).card := by
  classical
  let image := internal.image child
  have imageSub : image ⊆ s := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact children p hp
  have sameCard : (s \ image).card = (s \ internal).card := by
    rw [card_sdiff_of_subset imageSub, card_sdiff_of_subset inside]
    simp [image, card_image_of_injOn inj]
  have imageProd : ∏ q ∈ image, potential q = ∏ p ∈ internal, potential (child p) :=
    prod_image inj
  have edgeProd : (∏ p ∈ internal, weight p) * (∏ q ∈ image, potential q) ≤
      ∏ p ∈ internal, potential p := by
    rw [imageProd, ← prod_mul_distrib]
    exact prod_le_prod' edge
  have termProd : ∏ p ∈ s \ internal, weight p ≤
      c ^ (s \ internal).card * ∏ p ∈ s \ internal, potential p := by
    simpa only [prod_mul_distrib, prod_const] using prod_le_prod' terminal
  have total : (∏ p ∈ s, weight p) * (∏ q ∈ image, potential q) ≤
      c ^ (s \ internal).card * ∏ p ∈ s, potential p := by
    rw [← prod_sdiff inside (f := weight), ← prod_sdiff inside (f := potential)]
    simpa only [mul_assoc] using Nat.mul_le_mul termProd edgeProd
  have imagePos : 0 < ∏ q ∈ image, potential q :=
    prod_pos (fun q hq => positive q (imageSub hq))
  rw [← prod_sdiff imageSub (f := potential), ← mul_assoc] at total
  have cancelled := Nat.le_of_mul_le_mul_right total imagePos
  have rootProd : ∏ p ∈ s \ image, potential p ≤ bound ^ (s \ image).card := by
    simpa only [prod_const] using
      prod_le_prod' (fun p (hp : p ∈ s \ image) => capacity p (mem_sdiff.mp hp).1)
  rw [sameCard] at rootProd
  rw [mul_pow]
  exact cancelled.trans (Nat.mul_le_mul_left _ rootProd)

end UnitaryForest



namespace ForestEdges
open Finset




theorem terminal_smooth {s : Finset ℕ} {p : ℕ} (hp : p ∈ s \ (fun (s : Finset ℕ) => s.filter (fun p => ∃ q ∈ (p+1).primeFactors, 3 < q)) s) :
    ∀ q ∈ (p+1).primeFactors, q = 2 ∨ q = 3 := by
  intro q hq
  have h := (Nat.prime_of_mem_primeFactors hq).two_le
  by_contra! bad
  exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,q,hq,by omega⟩)

theorem simple {n p : ℕ} (hn : n ≠ 0)
    (rep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (hp : p ∈ (n.primeFactors.filter (3 < ·))) : n.factorization p = 1 := by
  obtain ⟨hmem,large⟩ := mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hmem
  have hpos := hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hmem)
  by_contra! bad
  have he := (rep p).mp ⟨hprime,by omega,(hprime.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩
  omega

theorem structure_of_balance {n : ℕ} (hn : n ≠ 0)
    (bal : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)
    (rep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) :
    ∃ child : ℕ→ℕ, (∀ p∈(fun (s : Finset ℕ) => s.filter (fun p => ∃ q ∈ (p+1).primeFactors, 3 < q)) ((n.primeFactors.filter (3 < ·))), child p∈(n.primeFactors.filter (3 < ·))) ∧
      Set.InjOn child ((fun (s : Finset ℕ) => s.filter (fun p => ∃ q ∈ (p+1).primeFactors, 3 < q)) ((n.primeFactors.filter (3 < ·)))) ∧
      (∀ p∈(fun (s : Finset ℕ) => s.filter (fun p => ∃ q ∈ (p+1).primeFactors, 3 < q)) ((n.primeFactors.filter (3 < ·))), 2^((p+1).factorization 2)*(child p-1) ≤ p-1) := by
  classical
  let I := (fun (s : Finset ℕ) => s.filter (fun p => ∃ q ∈ (p+1).primeFactors, 3 < q)) ((n.primeFactors.filter (3 < ·)))
  have pick (p : ℕ) (h : p ∈ I) : ∃ q ∈ (p+1).primeFactors, 3 < q :=
    (mem_filter.mp h).2
  let c (p : ℕ) := if h : p ∈ I then (pick p h).choose else 0
  have spec (p : ℕ) (h : p ∈ I) : c p ∈ (p+1).primeFactors ∧ 3 < c p := by
    simpa only [c,dif_pos h] using (pick p h).choose_spec
  have parent_mem {p : ℕ} (h : p ∈ I) : p ∈ (n.primeFactors.filter (3 < ·)) := (mem_filter.mp h).1
  have parent_pf {p : ℕ} (h : p ∈ I) : p ∈ n.primeFactors := (mem_filter.mp (parent_mem h)).1
  have component {p : ℕ} (h : p ∈ I) : c p ∣ 1+p^n.factorization p := by
    simpa only [simple hn rep (parent_mem h),pow_one,add_comm] using
      Nat.dvd_of_mem_primeFactors (spec p h).1
  have cop {p : ℕ} (h : p ∈ I) : (c p).Coprime 2 :=
    (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (spec p h).1) Nat.prime_two).mpr
      (by have := (spec p h).2; omega)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro p h
    have d := (component h).trans (Finset.dvd_prod_of_mem (fun j => 1+j^n.factorization j) (parent_pf h))
    rw [bal] at d
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (spec p h).1,
      (cop h).dvd_of_dvd_mul_left d,hn⟩,(spec p h).2⟩
  · intro p hp r hr eq
    by_contra ne
    have d1 := component hp
    have d2 : c p ∣ 1+r^n.factorization r := eq.symm ▸ component hr
    have both := Finset.prod_dvd_prod_of_subset {p,r} n.primeFactors (fun j => 1+j^n.factorization j)
      (by intro z hz; simp only [mem_insert,mem_singleton] at hz
          rcases hz with rfl|rfl <;> first | exact parent_pf hp | exact parent_pf hr)
    have d : (c p)^2 ∣ 2*n := by
      rw [←bal,sq]
      exact (mul_dvd_mul d1 d2).trans (by simpa [ne] using both)
    have hs := ((cop hp).pow_left 2).dvd_of_dvd_mul_left d
    have big := (spec p hp).2
    have e := (rep (c p)).mp ⟨Nat.prime_of_mem_primeFactors (spec p hp).1,by omega,hs⟩
    omega
  · intro p hp
    let t := (p+1).factorization 2
    have dp : 2^t ∣ p+1 := Nat.ordProj_dvd (p+1) 2
    have dq := Nat.dvd_of_mem_primeFactors (spec p hp).1
    have d := ((cop hp).symm.pow_left t).mul_dvd_of_dvd_of_dvd dp dq
    have le := Nat.le_of_dvd (Nat.succ_pos p) d
    have pp := Nat.prime_of_mem_primeFactors (parent_pf hp)
    have large : 3 < p := (mem_filter.mp (parent_mem hp)).2
    have odd := pp.odd_of_ne_two (by omega)
    have de : 2 ∣ p+1 := by obtain ⟨k,hk⟩ := odd; omega
    have ht : 0 < t := Nat.prime_two.factorization_pos_of_dvd (by omega) de
    have two : 2 ≤ 2^t := by exact (Nat.pow_le_pow_right (by decide : 0 < 2) ht : 2^1 ≤ 2^t)
    have cq := (spec p hp).2
    change 2^t*(c p-1) ≤ p-1
    rw [Nat.mul_sub,Nat.mul_one]
    omega

theorem binary_accounting {n : ℕ} (hn : n ≠ 0)
    (bal : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)
    (rep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (h2 : 2∣n) (h3 : 3∣n) :
    n.factorization 2 + 1 = (1+3^n.factorization 3).factorization 2 +
      ∑ p ∈ (n.primeFactors.filter (3 < ·)), (p+1).factorization 2 := by
  have m2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h2,hn⟩
  have m3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h3,hn⟩
  have eq : n.primeFactors = insert 2 (insert 3 ((n.primeFactors.filter (3 < ·)))) := by
    ext p
    by_cases hp : p=2
    · subst p; simp [m2]
    by_cases hq : p=3
    · subst p; simp [m3]
    simp only [mem_insert,hp,hq,mem_filter,false_or,iff_self_and]
    intro m
    have := (Nat.prime_of_mem_primeFactors m).two_le
    omega
  have sum := congrArg (fun m : ℕ => m.factorization 2) bal
  change (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization 2 = (2*n).factorization 2 at sum
  rw [Nat.factorization_prod_apply (by intros; omega),Nat.factorization_mul (by decide) hn,
    Finsupp.add_apply,eq] at sum
  simp only [sum_insert (show (2:ℕ) ∉ insert 3 ((n.primeFactors.filter (3 < ·))) by simp),
    sum_insert (show (3:ℕ) ∉ (n.primeFactors.filter (3 < ·)) by simp)] at sum
  have pe := Nat.prime_two.factorization_pos_of_dvd hn h2
  have de := dvd_pow_self 2 pe.ne'
  have bin : (1+2^n.factorization 2).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  have sumeq : (∑ x ∈ (n.primeFactors.filter (3 < ·)), (1+x^n.factorization x).factorization 2) =
      ∑ x ∈ (n.primeFactors.filter (3 < ·)), (x+1).factorization 2 := Finset.sum_congr rfl (fun x hx => by
        rw [simple hn rep hx,pow_one,add_comm])
  rw [sumeq,bin] at sum
  have k : (2:ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
  omega

end ForestEdges



namespace UnitaryTerminal

/-- Encode each smooth successor by its two exponents. -/
theorem count_smooth {T : Finset ℕ} {P : ℕ}
    (bounded : ∀ p ∈ T, p ≤ P)
    (smooth : ∀ p ∈ T, ∀ q ∈ (p+1).primeFactors, q=2 ∨ q=3) :
    T.card ≤ (Nat.log 2 (P+1) + 1)^2 := by
  classical
  let encode (p : ℕ) := ((p+1).factorization 2, (p+1).factorization 3)
  have decode {p : ℕ} (hp : p ∈ T) :
      2^(encode p).1 * 3^(encode p).2 = p+1 := by
    apply Nat.eq_of_factorization_eq (by positivity) (by omega)
    intro q
    rw [Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
      Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
    by_cases e2 : q=2
    · subst q; simp [encode]
    by_cases e3 : q=3
    · subst q; simp [encode]
    have hz : (p+1).factorization q = 0 := by
      by_contra h
      have hm : q ∈ (p+1).primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h
      exact (smooth p hp q hm).elim e2 e3
    simp [Finsupp.smul_single,e2,e3,hz]
  let grid := Finset.range (Nat.log 2 (P+1) + 1)
  have maps : Set.MapsTo encode (↑T) (↑(grid ×ˢ grid)) := by
    intro p hp
    have h := decode hp
    have hb := bounded p hp
    have h₂ : 2^(encode p).1 ≤ P+1 := by
      have := Nat.le_mul_of_pos_right (2^(encode p).1) (by positivity : 0 < (3:ℕ)^(encode p).2)
      omega
    have h₃ : 2^(encode p).2 ≤ P+1 := by
      have htwo : 2^(encode p).2 ≤ 3^(encode p).2 := Nat.pow_le_pow_left (by decide) _
      have := Nat.le_mul_of_pos_left (3^(encode p).2) (by positivity : 0 < (2:ℕ)^(encode p).1)
      omega
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_log_of_pow_le (by decide) h₂)),Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) h₃))⟩
  have inj : Set.InjOn encode (↑T) := by
    intro p hp q hq eq
    have hh := decode hp
    rw [eq, decode hq] at hh
    omega
  simpa [grid,pow_two] using Finset.card_le_card_of_injOn encode maps inj

theorem ternaryContribution (b : ℕ) : (1+3^b).factorization 2 ≤ 2 := by
  have cycle (k : ℕ) : 3^k % 8 = 1 ∨ 3^k % 8 = 3 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> decide
  by_contra! h
  have hd := (Nat.prime_two.pow_dvd_iff_le_factorization
    (by positivity : 1 + 3^b ≠ 0)).mpr (show 3 ≤ (1+3^b).factorization 2 by omega)
  change 8 ∣ 1 + 3^b at hd
  have := cycle b
  omega

/-- Convert the product estimate to a polynomial in the binary logarithm. -/
theorem exponent_budget {A P t : ℕ} (ht : t ≤ (Nat.log 2 (P+1)+1)^2)
    (hb : 2^A ≤ (2*P)^t) :
    A ≤ (Nat.log 2 (P+1)+2)*(Nat.log 2 (P+1)+1)^2 := by
  let L := Nat.log 2 (P+1)
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (P+1)
  have hbase : 2*P ≤ 2^(L+2) := by
    rw [pow_succ]; dsimp [L]; omega
  have h₁ := Nat.pow_le_pow_left hbase t
  have h₂ : (2^ (L+2))^t ≤ (2^(L+2))^((L+1)^2) :=
    Nat.pow_le_pow_right (by positivity) ht
  have h := hb.trans (h₁.trans h₂)
  rw [← pow_mul] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

end UnitaryTerminal

namespace Erdos1052Forest

/-- A binary exponent bound in terms of any upper bound for the prime divisors of n. -/
theorem binary_exponent_bound {n P : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (bounded : ∀ p ∈ n.primeFactors, p ≤ P) :
    padicValNat 2 n ≤ 1 + (Nat.log 2 (P+1)+2)*(Nat.log 2 (P+1)+1)^2 := by
  classical
  have hn := unit.2.ne'
  have balance := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul unit
  rw [← Nat.factorization_def n Nat.prime_two]
  by_cases h2 : 2 ∣ n
  · have h3sq := ((rep 3).mpr rfl).2.2
    have h3 : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans h3sq
    let S := (n.primeFactors.filter (3 < ·))
    let I := (fun (s : Finset ℕ) => s.filter (fun p => ∃ q ∈ (p+1).primeFactors, 3 < q)) S
    let w (p : ℕ) := 2^((p+1).factorization 2)
    obtain ⟨child, into, inj, edge⟩ := ForestEdges.structure_of_balance hn balance rep
    have inside : I ⊆ S := Finset.filter_subset _ _
    have large {p : ℕ} (hp : p ∈ S) : 3 < p := (Finset.mem_filter.mp hp).2
    have cap {p : ℕ} (hp : p ∈ S) : p ≤ P := bounded p (Finset.mem_filter.mp hp).1
    have charge := UnitaryForest.forestProductBound S I child (fun p => p-1) w P 2
      inside inj into (fun p hp => by have := large hp; omega)
      (fun p hp => by have := cap hp; omega) edge (by
        intro p hp
        have := large (Finset.mem_sdiff.mp hp).1
        have hw : w p ≤ p+1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (p+1) 2)
        omega)
    have terminalCount := UnitaryTerminal.count_smooth (T := S \ I) (P := P)
      (fun p hp => cap (Finset.mem_sdiff.mp hp).1)
      (fun _ hp => ForestEdges.terminal_smooth hp)
    have charge' : 2^(∑ p ∈ S, (p+1).factorization 2) ≤ (2*P)^(S \ I).card := by
      simpa only [w,Finset.prod_pow_eq_pow_sum] using charge
    have estimate := UnitaryTerminal.exponent_budget terminalCount charge'
    have account := ForestEdges.binary_accounting hn balance rep h2 h3
    change n.factorization 2 + 1 = _ + ∑ p ∈ S, (p+1).factorization 2 at account
    have := UnitaryTerminal.ternaryContribution (n.factorization 3)
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd h2]
    omega

end Erdos1052Forest

private theorem not_dvd_two_pow_add_one_of_mod_eight_eq_seven {p m : ℕ}
    (hp : p.Prime) (hp8 : p % 8 = 7) : ¬ p ∣ 2 ^ m + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hsq : IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]
    exact Or.inr (by omega)
  obtain ⟨x, hx⟩ := hsq
  have hx2 : x ^ 2 = (2 : ZMod p) := by rw [sq]; exact hx.symm
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hx2
    have h20 : ((2 : ℕ) : ZMod p) = 0 := by simpa using hx2.symm
    have hpd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have := Nat.le_of_dvd (by decide) hpd2
    omega
  have h2pow : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    rw [← hx2, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hx0
  intro hdiv
  have hzm : (2 : ZMod p) ^ m = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ m + 1) p).mpr hdiv
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hodd : Odd ((p - 1) / 2) := Nat.odd_iff.mpr (by omega)
  have h1 : ((2 : ZMod p) ^ m) ^ ((p - 1) / 2) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, h2pow, one_pow]
  have h2 : ((2 : ZMod p) ^ m) ^ ((p - 1) / 2) = -1 := by
    rw [hzm, hodd.neg_one_pow]
  have heq : (1 : ZMod p) = -1 := h1.symm.trans h2
  have h20 : ((2 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination heq
  have hpd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
  have := Nat.le_of_dvd (by decide) hpd2
  omega

theorem successor_bound {n p J B : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q = 3)
    (pm : p ∈ n.primeFactors) (large : 3 < p) (seed : p ∣ 2^(padicValNat 2 n)+1)
    (ternary : (p+1).factorization 3 ≤ J)
    (children : ∀ q ∈ (p+1).primeFactors, 3 < q → q ≤ B) :
    p ≤ (4+3^J+B)^(max B 3+1) := by
  classical
  have hn := unit.2.ne'
  have hp := Nat.prime_of_mem_primeFactors pm
  have ep : n.factorization p = 1 := ForestEdges.simple hn rep (Finset.mem_filter.mpr ⟨pm,large⟩)
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul unit
  have component : p+1 ∣ 2*n := by
    rw [←bal]
    simpa only [ep,pow_one,add_comm] using
      (Finset.dvd_prod_of_mem (fun i => 1+i^n.factorization i) pm)
  have twos : (p+1).factorization 2 ≤ 2 := by
    by_contra! gt
    have hd : 8 ∣ p+1 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr
      (show 3 ≤ (p+1).factorization 2 by omega)
    exact not_dvd_two_pow_add_one_of_mod_eight_eq_seven hp (by omega) seed
  have primePower (q : ℕ) (hq : q ∈ (p+1).primeFactors) :
      q^((p+1).factorization q) ≤ 4+3^J+B := by
    by_cases q2 : q=2
    · subst q
      exact (show 2^(p+1).factorization 2 ≤ 4 from Nat.pow_le_pow_right (by decide) twos).trans
        ((Nat.le_add_right 4 _).trans (Nat.le_add_right _ _))
    by_cases q3 : q=3
    · subst q
      have h := Nat.pow_le_pow_right (by decide : 0 < 3) ternary
      omega
    have pq := Nat.prime_of_mem_primeFactors hq
    have qb := children q hq (by have := pq.two_le; omega)
    have el : (p+1).factorization q ≤ 1 := by
      by_contra! gt
      have hs := (pq.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mpr
        (show 2 ≤ (p+1).factorization q by omega)
      have hc := ((Nat.coprime_primes pq Nat.prime_two).mpr q2).pow_left 2
      exact q3 ((rep q).mp ⟨pq,q2,hc.dvd_of_dvd_mul_left (hs.trans component)⟩)
    have h := Nat.pow_le_pow_right pq.pos el
    rw [pow_one] at h
    exact h.trans (qb.trans (Nat.le_add_left _ _))
  have sub : (p+1).primeFactors ⊆ Finset.range (max B 3+1) := by
    intro q hq
    by_cases big : 3 < q
    · exact Finset.mem_range.mpr (by have := children q hq big; omega)
    · exact Finset.mem_range.mpr (by omega)
  have cnt := Finset.card_le_card sub
  rw [Finset.card_range] at cnt
  have val := Nat.prod_primeFactors_pow_factorization (by omega : p+1 ≠ 0)
  have prodBound := Finset.prod_le_prod' primePower
  simp only [Finset.prod_const] at prodBound
  have h := (val.le.trans prodBound).trans (Nat.pow_le_pow_right (by positivity) cnt)
  omega

def H1 : Prop :=
  ∃ J : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    5 ∣ n →
    800 < n.factorization 3 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ p ∈ n.primeFactors, (∀ q ∈ n.primeFactors, q ≤ p) →
    p ∣ 2^(padicValNat 2 n)+1 → ¬ p ∣ 3^(n.factorization 3)+1 → padicValNat 2 n ≤ 1 + (Nat.log 2 (p+1)+2)*(Nat.log 2 (p+1)+1)^2 → (p+1).factorization 3 ≤ J

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    5 ∣ n →
    800 < n.factorization 3 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ p ∈ n.primeFactors, (∀ q ∈ n.primeFactors, q ≤ p) →
    p ∣ 2^(padicValNat 2 n)+1 → ¬ p ∣ 3^(n.factorization 3)+1 → padicValNat 2 n ≤ 1 + (Nat.log 2 (p+1)+2)*(Nat.log 2 (p+1)+1)^2 → ∀ q ∈ (p+1).primeFactors, 3 < q → q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2.H1 := by
  rintro ⟨J, hj⟩ ⟨B, hb⟩
  let M := (4+3^J+B)^(max B 3+1)
  refine ⟨1 + (Nat.log 2 (M+1)+2)*(Nat.log 2 (M+1)+1)^2, ?_⟩
  intro n unit rep five high sieve3 sieve2 p pm bound src exclusive
  have budget := Erdos1052Forest.binary_exponent_bound unit rep bound
  have hj' := hj n unit rep five high sieve3 sieve2 p pm bound src exclusive budget
  have hb' := hb n unit rep five high sieve3 sieve2 p pm bound src exclusive budget
  have mem5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,five,unit.2.ne'⟩
  have big := bound 5 mem5
  have hM : p ≤ M := successor_bound unit rep pm (by omega) src hj' hb'
  have hL : Nat.log 2 (p+1) ≤ Nat.log 2 (M+1) := Nat.log_mono_right (by omega)
  refine ⟨padicValNat 2 n, budget.trans ?_, src⟩
  gcongr

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2_H1_R3
