import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1
import Mathlib

/-!
The analytic step bounds what is lost on deleting any collection of simple primes whose
successors have nontrivial odd part supported on the repeated primes. The two residue
classes give different geometric sums. Keeping the sign in the smooth Euler product
gives a bound for the actual complement, independent of the number of leaves.

Below the cutoff for the least repeated prime, the number of repeated primes is bounded.
Coprime seed divisors that are two modulo three each consume a separate place and pay
a minimum reciprocal weight, even if their prime factors are unknown. The certificates
exclude every odd multiple of 8064 and of 615680. Submission 60911 treated the 8064 class in the
991/1783 subfamily. The 615680 certificate uses four primes and eight
unfactored blocks at odd exponent indices 1, 5, 13, 37 and 65. Factors at the last four
indices were located using the Cunningham and FactorDB tables. Above the cutoff,
the remaining question is a strict deficit in the abundancy of a complement of simple
leaves. The cutoff was proposed in team note 349581. The leaf parity observation comes
from team note 340605.
-/

-- uses note #340605
-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2
-- Credit: @betaww

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2
  (prod_eq_two_mul_up factorization_eq_one_of_notMem)

/-- Each pairwise coprime inert block must contribute a different repeated prime.
The lower and upper endpoints allow additional known divisors without double counting. -/
theorem block_witnesses {S T C : Finset ℕ} (subset : T ⊆ S)
    (spec : ∀ m ∈ C, m % 3 = 2 ∧ ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 2 → p ∈ S)
    (cop : ∀ m ∈ C, ∀ m' ∈ C, m ≠ m' → m.Coprime m')
    (avoid : ∀ m ∈ C, ∀ p ∈ T, ¬ p ∣ m) :
    ∃ V : Finset ℕ, V ⊆ S ∧ V.card = T.card + C.card ∧
      (∑ p ∈ T, 1/(p:ℚ)) + (∑ m ∈ C, 1/(m:ℚ)) ≤ ∑ v ∈ V, 1/(v:ℚ) := by
  classical
  have witness (m : ℕ) (hm : m ∈ C) :
      ∃ p, p.Prime ∧ p ∣ m ∧ p % 3 = 2 := exists_prime_mod3 m (spec m hm).1
  let f (m : ℕ) := if hm : m ∈ C then (witness m hm).choose else 1
  have prop (m : ℕ) (hm : m ∈ C) :
      (f m).Prime ∧ f m ∣ m ∧ f m % 3 = 2 := by
    simpa only [f, dif_pos hm] using (witness m hm).choose_spec
  have inj : Set.InjOn f (C : Set ℕ) := by
    intro m hm m' hm' eq
    by_contra ne
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨f m,(prop m hm).1,(prop m hm).2.1,
      eq ▸ (prop m' hm').2.1⟩) (cop m hm m' hm' ne)
  have disj : Disjoint T (C.image f) := by
    rw [Finset.disjoint_left]
    intro p hp hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    exact avoid m hm (f m) hp (prop m hm).2.1
  have sub : T ∪ C.image f ⊆ S := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact subset hp
    · obtain ⟨m,hm,rfl⟩ := mem_image.mp hp
      exact (spec m hm).2 _ (prop m hm).1 (prop m hm).2.1 (prop m hm).2.2
  refine ⟨_,sub,by rw [card_union_of_disjoint disj,card_image_of_injOn inj],?_⟩
  rw [sum_union disj,sum_image inj]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro m hm
  have pos : 0 < m := by have := (spec m hm).1; omega
  have lower := (prop m hm).1.pos
  have le := Nat.le_of_dvd pos (prop m hm).2.1
  exact one_div_le_one_div_of_le (by exact_mod_cast lower) (by exact_mod_cast le)

private theorem sum_lower (S : Finset ℕ) (f : ℕ → ℚ) (nonneg : ∀ z ∈ S, 0 ≤ f z) :
    1 + ∑ z ∈ S, f z ≤ ∏ z ∈ S, (1 + f z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert z S hz ih =>
    have sub (u) (h : u ∈ S) := nonneg u (mem_insert_of_mem h)
    have hz0 := nonneg z (mem_insert_self ..)
    have total := sum_nonneg sub
    have step := mul_le_mul_of_nonneg_left (ih sub) (by linarith : 0 ≤ 1 + f z)
    rw [sum_insert hz,prod_insert hz]
    nlinarith [mul_nonneg hz0 total]

/-- An admissible set has a common budget for certified cardinality and reciprocal mass. -/
theorem budget {S T : Finset ℕ} {m : ℕ} (sub : T ⊆ S) (count : m ≤ S.card)
    (size : ∀ z ∈ S, S.card + 3 ≤ z)
    (limit : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) :
    ((m:ℚ)+3) * ∑ p ∈ T, 1/(p:ℚ) ≤ 4/2097 := by
  let s := (S.card:ℚ)
  have h (z : ℕ) (hz : z ∈ S) : s+3 ≤ (z:ℚ) := by dsimp [s]; exact_mod_cast size z hz
  have hs : 0 ≤ s := by positivity
  have prod := sum_lower S (fun z => (s+3) * (1/(z:ℚ))) (fun z _ => by positivity)
  have cmp : ∏ z ∈ S, (1 + (s+3) * (1/(z:ℚ))) ≤ ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-s)) := by
    apply prod_le_prod (fun _ _ => by positivity)
    intro z hz
    have sz := h z hz
    have zp : (0:ℚ) < z := by linarith
    rw [le_div_iff₀ (by linarith)]
    have id : (z:ℚ)*(1/(z:ℚ))=1 := by field_simp
    have pos : 0 ≤ (s+3)*(1/(z:ℚ))*(2+s) := by positivity
    calc
      (1+(s+3)*(1/(z:ℚ)))*((z:ℚ)-2-s)
          = (z:ℚ)-2-s+(s+3)*((z:ℚ)*(1/(z:ℚ)))-(s+3)*(1/(z:ℚ))*(2+s) := by ring
      _ ≤ (z:ℚ)+1 := by rw [id]; linarith
  rw [← mul_sum] at prod
  have caps := prod.trans (cmp.trans limit)
  have st : ∑ p ∈ T, 1/(p:ℚ) ≤ ∑ p ∈ S, 1/(p:ℚ) :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
  have k : (m:ℚ) ≤ s := by dsimp [s]; exact_mod_cast count
  have tn : (0:ℚ) ≤ ∑ p ∈ T, 1/(p:ℚ) := sum_nonneg fun _ _ => by positivity
  have fine := mul_le_mul (by linarith : (m:ℚ)+3 ≤ s+3) st tn (by linarith)
  linarith

/-- A certificate uses named primes and unfactored coprime divisors of the seed
that are two modulo three. Each block pays its own reciprocal as a minimum charge. -/
theorem seed_certificate {n : ℕ} {S T C : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pos : 0 < padicValNat 2 n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (size : ∀ z ∈ S, S.card + 3 ≤ z)
    (limit : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (ordinary : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1)
    (named : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ∣ 1 + 2^(padicValNat 2 n) ∧
      (p % 3 = 2 ∨ ∃ r : ℕ, r.Coprime 2 ∧ r ∣ p+1 ∧ ¬ r ∣ n))
    (blocks : ∀ m ∈ C, m ∣ 1 + 2^(padicValNat 2 n) ∧ m % 3 = 2 ∧ ¬2∣m ∧ ¬5∣m)
    (cop : ∀ m ∈ C, ∀ m' ∈ C, m ≠ m' → m.Coprime m')
    (avoid : ∀ m ∈ C, ∀ p ∈ T, ¬ p ∣ m) :
    ((T.card:ℚ) + C.card + 3) *
      ((∑ p ∈ T, 1/(p:ℚ)) + (∑ m ∈ C, 1/(m:ℚ))) ≤ 4/2097 := by
  have e := Nat.factorization_def n Nat.prime_two
  have two : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have src (q : ℕ) (hq : q ∈ n.primeFactors) : 1+q^n.factorization q ∣ 2*n := by
    rw [← prod_eq_two_mul_up hn]
    exact dvd_prod_of_mem _ hq
  have seed : 1+2^padicValNat 2 n ∣ 2*n := e ▸ src 2 two
  have mem (p : ℕ) (hp : p.Prime) (ne : p ≠ 2) (div : p ∣ 1+2^padicValNat 2 n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,(hp.dvd_mul.mp (div.trans seed)).resolve_left (by
      intro h
      exact ne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)),hn.2.ne'⟩
  have member (p : ℕ) (hp : p.Prime) (p2 : p ≠ 2) (p5 : p ≠ 5)
      (dv : p ∣ 1+2^padicValNat 2 n) (res : p%3=2) : p ∈ S := by
    by_contra ns
    have := ordinary p (mem p hp p2 dv) p2 (by omega) p5 ns
    omega
  have sub : T ⊆ S := by
    intro p hp
    obtain ⟨pp,p2,p5,dv,h⟩ := named p hp
    rcases h with res | ⟨r,cr,rd,no⟩
    · exact member p pp p2 p5 dv res
    · by_contra ns
      have m := mem p pp p2 dv
      have eq := factorization_eq_one_of_notMem hn.2 hs pp p2 (Nat.dvd_of_mem_primeFactors m) ns
      have s := src p m
      rw [eq,pow_one,add_comm] at s
      exact no (cr.dvd_of_dvd_mul_left (rd.trans s))
  obtain ⟨V, vsub, card, weight⟩ := block_witnesses sub (C:=C) (fun m hm => by
    obtain ⟨dv,res,odd,five⟩ := blocks m hm
    refine ⟨res,fun p pp pd pr => member p pp (fun e => odd (e ▸ pd)) (fun e => five (e ▸ pd))
      (pd.trans dv) pr⟩) cop avoid
  have cap := budget vsub (card_le_card vsub) size limit
  rw [card,Nat.cast_add] at cap
  exact (mul_le_mul_of_nonneg_left weight (by positivity)).trans cap

open Finset

private theorem bonferroni (S : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 1) :
    1 - ∑ p ∈ S, f p ≤ ∏ p ∈ S, (1 - f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have h := hf p (mem_insert_self ..)
    have hs (q) (hq : q ∈ S) := hf q (mem_insert_of_mem hq)
    have total := sum_nonneg (fun q hq => (hs q hq).1)
    have step := mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr h.2)
    rw [sum_insert hp,prod_insert hp]
    nlinarith [mul_nonneg h.1 total]

/-- The product outside all eligible simple leaves lies within 1/170000000000 of two,
once the common admissibility budget holds and every repeated prime exceeds the cutoff. -/
theorem small_signed (S : Finset ℕ)
    (large : ∀ p ∈ S, 10^20 ≤ p)
    (cap : ((S.card:ℚ)+3) * (∑ p ∈ S, 1/(p:ℚ)) ≤ 4/2097) :
    (∏ p ∈ S, (p:ℚ)/((p:ℚ)-1)) + (1/3:ℚ)*(∏ p ∈ S, (p:ℚ)/((p:ℚ)-(if p%3=1 then (1:ℚ) else if p%3=2 then -1 else 0)))
      - 4/3 < 1/170000000000 := by
  let T := ∑ p ∈ S, 1/(p:ℚ)
  have t0 : 0 ≤ T := sum_nonneg fun _ _ => by positivity
  have lower (p : ℕ) (hp : p ∈ S) : (10^20:ℚ) ≤ (p:ℚ) := by exact_mod_cast large p hp
  have c (p : ℕ) (hp : p ∈ S) : 1/(p:ℚ) ≤ 1/(10^20:ℚ) :=
    one_div_le_one_div_of_le (by norm_num) (lower p hp)
  have hs : T ≤ (S.card:ℚ) * (1/(10^20:ℚ)) := by
    exact (sum_le_sum c).trans_eq (by simp [nsmul_eq_mul])
  change ((S.card:ℚ)+3) * T ≤ _ at cap
  have t : T ≤ 1/228000000000 := by
    by_contra! high
    have sq := mul_nonneg (sub_nonneg.mpr hs) t0
    nlinarith [mul_nonneg (le_of_lt high |> sub_nonneg.mpr) (by linarith : 0 ≤ T + 1/228000000000)]
  let P := ∏ p ∈ S, (p:ℚ)/((p:ℚ)-1)
  have hP : 0 ≤ P := prod_nonneg fun p hp => div_nonneg (by positivity) (by linarith [lower p hp])
  have a := bonferroni S (fun p => 1/(p:ℚ)) (fun p hp => ⟨by positivity,(c p hp).trans (by norm_num)⟩)
  have prodId : P * (∏ p ∈ S, (1-1/(p:ℚ))) = 1 := by
    dsimp only [P]
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro p hp
    have b := lower p hp
    field_simp [show (p:ℚ) ≠ 0 by linarith,show (p:ℚ)-1 ≠ 0 by linarith]
  have inv : (1-1/228000000000:ℚ)*P ≤ 1 := by
    have lo : 1-1/228000000000 ≤ 1-T := by linarith
    have bound := mul_le_mul_of_nonneg_left (lo.trans a) hP
    linarith
  have sig : ∏ p ∈ S, (p:ℚ)/((p:ℚ)-(if p%3=1 then (1:ℚ) else if p%3=2 then -1 else 0)) ≤ P := by
    apply prod_le_prod
    · intro p hp
      have lo := lower p hp
      split_ifs <;> exact div_nonneg (by positivity) (by linarith)
    · intro p hp
      have lo := lower p hp
      apply div_le_div_of_nonneg_left (by positivity) (by linarith)
      split_ifs <;> linarith
  change P+(1/3:ℚ)*_ -4/3 < _
  linarith

private theorem member_card_bound {S : Finset ℕ} (size : ∀ z ∈ S, S.card + 3 ≤ z)
    (lim : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) {z : ℕ} (hz : z ∈ S) :
    2101*S.card + 6299 ≤ 4*z := by
  have lo (w : ℕ) (hw : w ∈ S) : (S.card:ℚ)+3 ≤ w := by exact_mod_cast size w hw
  have one (w : ℕ) (hw : w ∈ S) : (1:ℚ) ≤ ((w:ℚ)+1)/((w:ℚ)-2-(S.card:ℚ)) := by
    have := lo w hw
    rw [le_div_iff₀ (by linarith)]
    linarith
  have sub : ({z} : Finset ℕ) ⊆ S := singleton_subset_iff.mpr hz
  have pr := prod_le_prod_of_subset_of_one_le
    (f:=fun w : ℕ => ((w:ℚ)+1)/((w:ℚ)-2-(S.card:ℚ))) sub
    (fun w hw => (zero_le_one.trans (one w (sub hw)))) (fun w hw _ => one w hw)
  rw [prod_singleton] at pr
  have h := pr.trans lim
  have := lo z hz
  rw [div_le_iff₀ (by linarith)] at h
  exact_mod_cast (by linarith : 2101*(S.card:ℚ)+6299 ≤ 4*(z:ℚ))

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2
  (prod_eq_two_mul_up factorization_eq_one_of_notMem)

private theorem prime1672699393 : Nat.Prime 1672699393 := by
  refine lucas_primality _ (5 : ZMod 1672699393) (by reduce_mod_char) (fun q hq hd => ?_)
  have f : 1672699393-1 = [2^9,3^2,7^1,13^1,3989^1].prod := by decide
  rw [f] at hd
  obtain ⟨x,hx,h⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)] <;>
    reduce_mod_char <;> decide

private theorem prime2709729793 : Nat.Prime 2709729793 := by
  refine lucas_primality _ (15 : ZMod 2709729793) (by reduce_mod_char) (fun q hq hd => ?_)
  have f : 2709729793-1 = [2^9,3^2,7^2,11^1,1091^1].prod := by decide
  rw [f] at hd
  obtain ⟨x,hx,h⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)] <;>
    reduce_mod_char <;> decide

/-- The exact target hypotheses exclude every odd multiple of 8064. -/
theorem not_8064 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (size : ∀ z∈S, S.card+3≤z)
    (limit : ∏ z∈S, ((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)) ≤ 2101/2097)
    (ordinary : ∀ p∈n.primeFactors, p≠2 → p≠3 → p≠5 → p∉S → p%3=1)
    (no13 : ¬13∣n) : padicValNat 2 n % 16128 ≠ 8064 := by
  intro residue
  let named8064 : Finset ℕ := {10753, 18433, 32257, 1672699393, 2709729793}

  let blocks8064 : Finset ℕ :=
    {2^128+1, 328516339886958171419482857961643272193,
      12914340854285079433782775726161803964147713}
  let a := padicValNat 2 n
  change a%16128=8064 at residue
  have pos : 0<a := by omega
  have contains : 1+2^8064 ∣ 1+2^a := by
    rw [show a=8064*(2*(a/16128)+1) by omega, pow_mul]
    simpa only [one_pow,Nat.add_comm] using
      (show Odd (2*(a/16128)+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow (2^8064) 1
  have small (p : ℕ) (excess : (4:ℚ)/2097 < 3*(1/(p:ℚ))) : p∉S := by
    intro mem
    have pay := budget (Finset.singleton_subset_iff.mpr mem)
      (Nat.zero_le S.card) size limit
    simp only [Nat.cast_zero,zero_add,Finset.sum_singleton] at pay
    exact (not_lt_of_ge pay) excess
  have inert (p : ℕ) (pp : p.Prime) (p2 : p≠2) (p3 : p≠3) (p5 : p≠5)
      (res : p%3=2) (excess : (4:ℚ)/2097 < 3*(1/(p:ℚ))) : ¬p∣n := by
    intro dv
    have := ordinary p (Nat.mem_primeFactors.mpr ⟨pp,dv,hn.2.ne'⟩) p2 p3 p5 (small p excess)
    omega
  have no71 : ¬71∣n := inert 71 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have no17 : ¬17∣n := inert 17 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have no149 : ¬149∣n := inert 149 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have no127sq : ¬127^2∣n := fun hd => small 127 (by norm_num) ((hs 127).mpr ⟨by norm_num, by decide, hd⟩)
  have no283 : ¬283∣n := by
    intro dv
    have pp : Nat.Prime 283 := by norm_num
    have mem : 283∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨pp,dv,hn.2.ne'⟩
    have one := factorization_eq_one_of_notMem hn.2 hs pp (by decide) dv (small 283 (by norm_num))
    have src : 1+283^n.factorization 283 ∣ 2*n := by
      rw [← prod_eq_two_mul_up hn]
      exact Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) mem
    rw [one,pow_one] at src
    exact no71 ((show Nat.Coprime 71 2 by decide).dvd_of_dvd_mul_left
      ((show 71∣1+283 by decide).trans src))
  have primes : ∀ p∈named8064, p.Prime := by
    intro p hp
    simp only [named8064,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime1672699393
    · exact prime2709729793
  have named_data : ∀ p∈named8064, p≠2 ∧ p≠5 ∧ p∣1+2^8064 := by decide +kernel
  have named (p : ℕ) (hm : p∈named8064) : p.Prime ∧ p≠2 ∧ p≠5 ∧ p∣1+2^a ∧
      (p%3=2 ∨ ∃ r : ℕ, r.Coprime 2 ∧ r∣p+1 ∧ ¬r∣n) := by
    obtain ⟨p2,p5,pd⟩ := named_data p hm
    refine ⟨primes p hm,p2,p5,pd.trans contains,Or.inr ?_⟩
    simp only [named8064,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl
    · exact ⟨283,by decide,by decide,no283⟩
    · exact ⟨13,by decide,by decide,no13⟩
    · exact ⟨127^2,by decide,by decide,no127sq⟩
    · exact ⟨17,by decide,by decide,no17⟩
    · exact ⟨149,by decide,by decide,no149⟩
  have block_data : ∀ b∈blocks8064, b∣1+2^8064 ∧ b%3=2 ∧ ¬2∣b ∧ ¬5∣b := by decide +kernel
  have cap := seed_certificate (T:=named8064) (C:=blocks8064) hn pos hs size limit
    ordinary named (fun b hb => ⟨((block_data b hb).1).trans contains,(block_data b hb).2⟩)
    (by decide +kernel) (by decide +kernel)
  exact (not_lt_of_ge cap) (by decide +kernel)

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2
  (prod_eq_two_mul_up factorization_eq_one_of_notMem)

private theorem lift_seed_615680 {a d : ℕ} (h : a % (2*d) = d) :
    1+2^d ∣ 1+2^a := by
  have e : a = d*(2*(a/(2*d))+1) := by
    calc
      a = a % (2*d) + (2*d)*(a/(2*d)) := (Nat.mod_add_div ..).symm
      _ = _ := by rw [h]; ring
  rw [e, pow_mul]
  simpa only [one_pow, Nat.add_comm] using
    (show Odd (2*(a/(2*d))+1) from ⟨_, rfl⟩).nat_add_dvd_pow_add_pow (2^d) 1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
/-- The product bound and the ordinary-prime residue rule exclude
`v₂(n) = 615680 (mod 1231360)`. -/
theorem not_615680 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (size : ∀ z∈S, S.card+3≤z)
    (limit : ∏ z∈S, ((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)) ≤ 2101/2097)
    (ordinary : ∀ p∈n.primeFactors, p≠2 → p≠3 → p≠5 → p∉S → p%3=1) :
    padicValNat 2 n % 1231360 ≠ 615680 := by
  intro residue
  let a := padicValNat 2 n
  change a % 1231360 = 615680 at residue
  have pos : 0 < a := by omega
  have contains {d : ℕ} (div : 2*d ∣ 1231360) (base : 615680 % (2*d) = d) :
      1+2^d ∣ 1+2^a := by
    apply lift_seed_615680
    rw [← Nat.mod_mod_of_dvd a div, residue, base]

  have lower (z : ℕ) (hz : z∈S) : 2100 ≤ z := by
    have b := member_card_bound size limit hz
    have positive : 0 < S.card := card_pos.mpr ⟨z,hz⟩
    omega
  have no263 : ¬ 263 ∣ n := by
    intro dv
    have mem : 263 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, dv, hn.2.ne'⟩
    have bad := ordinary 263 mem (by decide) (by decide) (by decide)
      (fun h => (by decide : ¬2100≤263) (lower 263 h))
    exact (by decide : 263%3≠1) bad
  have no1051 : ¬ 1051 ∣ n := by
    intro dv
    have pp : Nat.Prime 1051 := by norm_num
    have mem := Nat.mem_primeFactors.mpr ⟨pp, dv, hn.2.ne'⟩
    have one := factorization_eq_one_of_notMem hn.2 hs pp (by decide) dv
      (fun h => (by decide : ¬2100≤1051) (lower 1051 h))
    have src : 1+1051^n.factorization 1051 ∣ 2*n := by
      rw [← prod_eq_two_mul_up hn]
      exact dvd_prod_of_mem (fun q => 1+q^n.factorization q) mem
    rw [one,pow_one] at src
    exact no263 ((show Nat.Coprime 263 2 by decide).dvd_of_dvd_mul_left
      ((show 263∣1+1051 by decide).trans src))

  let T : Finset ℕ := {13313, 39937, 37889, 151553}
  have primes : ∀ p∈T, p.Prime := by
    intro p hp
    simp only [T,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  have namedData : ∀ p∈T, p≠2 ∧ p≠5 ∧ (p∣1+2^3328 ∨ p∣1+2^9472) ∧
      (p%3=2 ∨ p=39937) := by decide +kernel
  have named (p : ℕ) (hp : p∈T) : p.Prime ∧ p≠2 ∧ p≠5 ∧ p∣1+2^a ∧
      (p%3=2 ∨ ∃ r : ℕ, r.Coprime 2 ∧ r∣p+1 ∧ ¬r∣n) := by
    obtain ⟨p2,p5,h,m⟩ := namedData p hp
    refine ⟨primes p hp,p2,p5,?_,?_⟩
    · rcases h with h|h <;> exact h.trans (contains (by decide) (by decide))
    · rcases m with m|rfl
      · exact Or.inl m
      · exact Or.inr ⟨1051,by decide,by decide,no1051⟩

  let X : ℕ := 2^256
  let L (d : ℕ) := (X^d+1)/(X+1)
  let P65 := ((X^65+1)*(X+1))/((X^5+1)*(X^13+1))
  let b5 : ℕ := 272693971663300508935482867377449426442211453531320321
  let b37 : ℕ := 609417699109823489
  let b65 : ℕ := 825887554585601
  -- The first coordinate is the odd part of a local exponent which supplies
  -- the block in the second coordinate.
  let rows : Finset (ℕ×ℕ) := {(1,X+1), (5,b5), (5,L 5 / b5),
    (13,L 13 / (13313*39937)), (37,b37), (37,L 37 / (37889*151553*b37)),
    (65,b65), (65,P65/b65)}
  let C := rows.image Prod.snd
  have rowData : ∀ w∈rows, let d := 256*w.1
      (2*d ∣ 1231360 ∧ 615680 % (2*d) = d) ∧
      w.2∣1+2^d ∧ w.2%3=2 ∧ ¬2∣w.2 ∧ ¬5∣w.2 := by decide +kernel
  have blocks (b : ℕ) (hb : b∈C) : b∣1+2^a ∧ b%3=2 ∧ ¬2∣b ∧ ¬5∣b := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    obtain ⟨⟨hd,hm⟩,localDiv,rest⟩ := rowData w hw
    exact ⟨localDiv.trans (contains hd hm),rest⟩
  have cop : ∀ b∈C, ∀ c∈C, b≠c → b.Coprime c := by decide +kernel
  have avoid : ∀ b∈C, ∀ p∈T, ¬p∣b := by decide +kernel
  have cap := seed_certificate (T:=T) (C:=C) hn pos hs size limit
    ordinary named blocks cop avoid
  have counts : T.card=4 ∧ C.card=8 := by decide +kernel
  rw [counts.1,counts.2] at cap
  have nonneg : 0 ≤ ∑ b∈C,1/(b:ℚ) := sum_nonneg fun _ _ => by positivity
  have strictBudget : 4/2097 < (15:ℚ)*∑ p∈T,1/(p:ℚ) := by decide +kernel
  push_cast at cap
  linarith only [nonneg,strictBudget,cap]

/-- An exact signed Euler bound for deleting any set of simple smooth leaves. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S L : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ p ≠ 3) → L ⊆ n.primeFactors →
    (∀ q ∈ L, n.factorization q = 1) →
    (∀ q ∈ L, 2 ∣ q+1 ∧ q%3=1 ∧ 1 < ((q+1)/2^(q+1).factorization 2 : ℕ) ∧
        ∀ r : ℕ, r.Prime → r ∣ ((q+1)/2^(q+1).factorization 2 : ℕ) → r ∈ S) →
    2 - ((∏ p ∈ S, (p:ℚ)/((p:ℚ)-1)) +
       (1/3:ℚ)*(∏ p ∈ S, (p:ℚ)/((p:ℚ)-(if p%3=1 then (1:ℚ) else if p%3=2 then -1 else 0))) - 4/3) ≤ (∏ p ∈ n.primeFactors \ L, (1+1/(p:ℚ)^n.factorization p))

/-- The bounded least-prime case, with bounded kernel size and an
unfactored certificate obstruction for every choice of seed blocks. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    32 ≤ padicValNat 2 n → 32 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 55 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 37 ≤ p ∧ p % 114 = 37 ∧ 19 ∣ 1 + p ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    (padicValNat 2 n % 16128 ≠ 8064 ∧ padicValNat 2 n % 1231360 ≠ 615680) →
    (∃ z ∈ S, z < 10^20) → 2101*S.card+6299 < 4*10^20 →
    (∀ T C : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ∣ 1+2^(padicValNat 2 n) ∧
        (p%3=2 ∨ ∃ r : ℕ, r.Coprime 2 ∧ r ∣ p+1 ∧ ¬r∣n)) →
      (∀ m ∈ C, m ∣ 1+2^(padicValNat 2 n) ∧ m%3=2 ∧ ¬2∣m ∧ ¬5∣m) →
      (∀ m ∈ C, ∀ d ∈ C, m ≠ d → m.Coprime d) →
      (∀ m ∈ C, ∀ p ∈ T, ¬p∣m) →
      ((T.card:ℚ)+C.card+3) *
        ((∑ p ∈ T, 1/(p:ℚ))+(∑ m ∈ C, 1/(m:ℚ))) ≤ 4/2097) →
    padicValNat 2 n ≤ A

/-- For sufficiently large binary exponents in an ultra-thin kernel, find simple
leaves whose remaining abundancy has the stated deficit. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    32 ≤ padicValNat 2 n → 32 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 55 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 37 ≤ p ∧ p % 114 = 37 ∧ 19 ∣ 1 + p ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    (padicValNat 2 n % 16128 ≠ 8064 ∧ padicValNat 2 n % 1231360 ≠ 615680) →
    (∀ z ∈ S, 10^20 ≤ z) → A < padicValNat 2 n →
    ∃ L : Finset ℕ, L ⊆ n.primeFactors ∧ (∀ q ∈ L, n.factorization q = 1) ∧
      (∀ q ∈ L, 2 ∣ q+1 ∧ q%3=1 ∧ 1 < ((q+1)/2^(q+1).factorization 2 : ℕ) ∧
        ∀ r : ℕ, r.Prime → r ∣ ((q+1)/2^(q+1).factorization 2 : ℕ) → r ∈ S) ∧
      (∏ p ∈ n.primeFactors \ L, (1+1/(p:ℚ)^n.factorization p)) ≤ 2 - 1/170000000000

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  rintro analytical ⟨A, bounded⟩ ⟨B, deficit⟩
  refine ⟨max A B, ?_⟩
  intro n hn ns S hs size lim age dv d3 d5 d7 d19 nd13 ord feed7 feed19
  have sz (p : ℕ) (h : p ∈ S) := (size p h).2
  have phases := And.intro (not_8064 hn hs sz lim ord nd13) (not_615680 hn hs sz lim ord)
  by_cases moderate : ∃ z ∈ S, z < 10^20
  · obtain ⟨z,hz,lt⟩ := moderate
    have card := (member_card_bound sz lim hz).trans_lt (Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < 4))
    apply le_trans _ (le_max_left A B)
    apply bounded n hn ns S hs size lim age dv d3 d5 d7 d19 nd13 ord feed7 feed19 phases
      ⟨z,hz,lt⟩ card
    intro T C named blocks cop avoid
    exact seed_certificate hn (by omega) hs sz lim ord named blocks cop avoid
  · have large (z : ℕ) (hz : z ∈ S) : 10^20 ≤ z :=
      le_of_not_gt fun h => moderate ⟨z,hz,h⟩
    by_cases done : padicValNat 2 n ≤ B
    · exact done.trans (le_max_right A B)
    obtain ⟨L,sub,simple,leaves,upper⟩ := deficit n hn ns S hs size lim age dv d3 d5 d7 d19
      nd13 ord feed7 feed19 phases large (by omega)
    have primes (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p≠3 := ⟨((hs p).mp hp).1, by
      have := (size p hp).1
      omega⟩
    have lower := analytical n hn S L primes sub simple leaves
    have cap := budget (S:=S) (T:=S) (fun _ h => h) (le_refl S.card) sz lim
    have tiny := small_signed S large cap
    linarith

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R2
