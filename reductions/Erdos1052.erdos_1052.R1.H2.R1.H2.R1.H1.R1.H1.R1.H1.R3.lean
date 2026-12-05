import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Finite thick kernels for the 223/607 branch

The two product inequalities bound the rank by 47. Under coordinatewise
convergence of supports of bounded rank, the tail factors tend to one.
The limiting product has odd denominator, so it differs from 5001/5000.
Compactness now gives a uniform cutoff for strictly thick witnesses.

Credit: @strantalis. The parent family is due to Adam Carter (PR #6451).
The finite-kernel argument is recorded in desk notes #210770 and #210873.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3

open Finset Filter
open scoped Topology

private theorem rank_bound (S : Finset ℕ) (ad : ∀ z∈S,128≤z ∧ S.card+3≤z)
    (thin : ∏ z∈S,(((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    (thick : 5001/5000 < ∏ z∈S,(1+5/(z:ℚ))) : S.card≤47 := by
  by_contra! high
  have each (z : ℕ) (m : z∈S) :
      (1+5/(z:ℚ))^10≤((z:ℚ)+1)/((z:ℚ)-2-S.card) := by
    have sz : (128:ℚ)≤z := by exact_mod_cast (ad z m).1
    have cr : (48:ℚ)≤S.card := by exact_mod_cast high
    have safe : (S.card:ℚ)+3≤z := by exact_mod_cast (ad z m).2
    have zp : (0:ℚ)<z := by linarith
    rw [show 1+5/(z:ℚ)=((z:ℚ)+5)/z by field_simp,div_pow]
    apply (div_le_div_iff₀ (by positivity) (by linarith)).mpr
    have poly : (0:ℚ)≤(z+1:ℚ)*(z:ℚ)^10-(z+5:ℚ)^10*(z-50:ℚ) := by ring_nf; positivity
    have mono := mul_le_mul_of_nonneg_left (show (z:ℚ)-2-S.card≤z-50 by linarith) (show (0:ℚ)≤(z+5:ℚ)^10 by positivity)
    linarith
  have comp := prod_le_prod (s:=S) (fun z _ => (show (0:ℚ)≤(1+5/(z:ℚ))^10 by positivity)) each
  rw [prod_pow] at comp
  have exp := pow_lt_pow_left₀ thick (by norm_num) (by decide : (10:ℕ)≠0)
  have bad:=exp.trans_le (comp.trans thin)
  norm_num at bad

private theorem retained {s : ℕ → Finset ℕ} (rank : ∀ i, (s i).card ≤ 47)
    (pr : ∀ i, ∀ q ∈ s i, q.Prime ∧ 2 < q)
    (w : ∀ i, 5001/5000 < ∏ q ∈ s i, (1+5/(q:ℚ))) (C : Set ℕ)
    (st : ∀ q, ∀ᶠ i in atTop, q ∈ s i ↔ q ∈ C) :
    ∃ Q : Finset ℕ, (↑Q : Set ℕ) = C ∧ 5001/5000 < ∏ q ∈ Q, (1+5/(q:ℚ)) := by
  classical
  have count (T : Finset ℕ) (inc : (↑T : Set ℕ) ⊆ C) : T.card ≤ 47 := by
    have live : ∀ᶠ i in atTop, T ⊆ s i :=
      (eventually_all_finset _).mpr (fun q m => (st q).mono (fun _ h => h.mpr (inc m)))
    obtain ⟨i,hi⟩ := live.exists
    exact (card_le_card hi).trans (rank i)
  have fin : C.Finite := by
    by_contra! bad
    obtain ⟨T,sub,sz⟩:=bad.exists_subset_card_eq 48
    have := count T sub; omega
  let Q:=fin.toFinset
  have rep : (↑Q:Set ℕ)=C := fin.coe_toFinset
  refine ⟨Q,rep,?_⟩
  let W (q : ℕ) : ℝ := 1+5/(q:ℝ)
  have one (q : ℕ) : 1≤W q := by dsimp [W]; apply le_add_of_nonneg_right; positivity
  let M:=∏q∈Q,W q
  have bound (k : ℕ) : (5001/5000:ℝ) ≤ M*(1+5/((k:ℝ)+1))^47 := by
    have agree : ∀ᶠ i in atTop,∀p∈range (k+1),p∈s i ↔ p∈C :=
      (eventually_all_finset _).mpr (fun p _ => st p)
    obtain ⟨i,ag⟩:=agree.exists
    let R:=s i
    have small : R∩Q⊆Q := inter_subset_right
    have core := prod_le_prod_of_subset_of_one_le (f:=W) small (fun q _ => (one q).trans' zero_le_one) (fun q _ _ => one q)
    have each (q : ℕ) (mq : q∈R\Q) : W q≤1+5/((k:ℝ)+1) := by
      have big : k<q := by
        by_contra! le
        exact (mem_sdiff.mp mq).2 (fin.mem_toFinset.mpr ((ag q (mem_range.mpr (by omega))).mp (mem_sdiff.mp mq).1))
      have den : (k:ℝ)+1≤q := by exact_mod_cast big
      dsimp [W]; gcongr
    have cnt : (R\Q).card≤47 := (card_le_card sdiff_subset).trans (rank i)
    have tail:=prod_le_prod (s:=R\Q) (fun q _ => (one q).trans' zero_le_one) each
    rw [prod_const] at tail
    have powc:=pow_le_pow_right₀ (show (1:ℝ)≤1+5/((k:ℝ)+1) by apply le_add_of_nonneg_right; positivity) cnt
    have comb:=mul_le_mul (tail.trans powc) core (prod_nonneg (fun q _ => (one q).trans' zero_le_one)) (by positivity)
    have dis : Disjoint (R\Q) (R∩Q) := by
      apply disjoint_left.mpr
      intro x h z; exact (mem_sdiff.mp h).2 (mem_inter.mp z).2
    have cov : (R\Q)∪(R∩Q)=R := by ext x; simp; tauto
    rw [←prod_union dis,cov] at comb
    have low : (5001/5000:ℝ)<∏q∈R,W q := by
      have b := (Rat.cast_lt (K:=ℝ)).mpr (w i)
      push_cast at b
      exact b
    dsimp [M]; linarith
  have z:=tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  have zz : Tendsto (fun k : ℕ => 1+5/((k:ℝ)+1)) atTop (𝓝 1) := by
    simpa only [mul_one_div, mul_zero,add_zero] using ((z.const_mul 5).const_add 1)
  have ge : (5001/5000:ℝ)≤M := le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using ((zz.pow 47).const_mul M)) bound
  have geQ : (5001/5000:ℚ)≤∏q∈Q,(1+5/(q:ℚ)) := by
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact ge
  apply lt_of_le_of_ne geQ
  intro eq
  have qp (q : ℕ) (m : q∈Q) : q.Prime ∧ 2<q := by
    have h:=fin.mem_toFinset.mp m
    obtain ⟨i,hi⟩ := (st q).exists
    exact pr i q (hi.mpr h)
  have id (q : ℕ) (m : q∈Q) : 1+5/(q:ℚ)=((q+5:ℕ):ℚ)/q := by
    have nz : (q:ℚ)≠0 := by exact_mod_cast (qp q m).1.ne_zero
    push_cast; field_simp
  rw [prod_congr rfl id,prod_div_distrib] at eq
  have nz : 0<∏q∈Q,(q:ℚ) := prod_pos (fun q m => by exact_mod_cast (qp q m).1.pos)
  have cross := (div_eq_div_iff (by norm_num : (5000:ℚ)≠0) nz.ne').mp eq
  have natEq : 5001*(∏q∈Q,q)=(∏q∈Q,(q+5))*5000 := by
    have c : ((5001*(∏q∈Q,q):ℕ):ℚ)=(((∏q∈Q,(q+5))*5000:ℕ):ℚ) := by
      push_cast
      push_cast at cross
      exact cross
    exact_mod_cast c
  have odd : Odd (∏q∈Q,q) := by
    rw [←Nat.not_even_iff_odd,even_iff_two_dvd]
    intro dv
    obtain ⟨q,mq,hq⟩:=(Nat.prime_two.prime.dvd_finsetProd_iff _).mp dv
    have eq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_two (qp q mq).1).mp hq
    have := (qp q mq).2
    omega
  have left := (show Odd 5001 by decide).mul odd
  rw [natEq] at left
  obtain ⟨t,ht⟩:=left
  omega

private theorem finite_kernels : ∃ B : ℕ, ∀ S : Finset ℕ, S.card ≤ 47 →
    (∀ q ∈ S, q.Prime ∧ 2 < q) → 5001/5000 < ∏ q ∈ S, (1+5/(q:ℚ)) →
    ∃ T : Finset ℕ, T ⊆ S ∧ T ⊆ range B ∧ 5001/5000 < ∏ q ∈ T, (1+5/(q:ℚ)) := by
  classical
  by_contra! no
  choose s rank pr thick bad using no
  let flag (i q : ℕ) := decide (q ∈ s i)
  obtain ⟨v,f,mono,cv⟩ := CompactSpace.tendsto_subseq flag
  let C : Set ℕ := {q | v q = true}
  have st (q : ℕ) : ∀ᶠ i in atTop, q ∈ s (f i) ↔ q ∈ C := by
    have t := (tendsto_pi_nhds.mp cv) q
    rw [nhds_discrete,tendsto_pure] at t
    filter_upwards [t] with i hi
    change decide (q ∈ s (f i)) = v q at hi
    change _ ↔ v q = true
    rw [←hi,decide_eq_true_eq]
  obtain ⟨T,rep,weight⟩ := retained (fun i => rank (f i)) (fun i => pr (f i))
    (fun i => thick (f i)) C st
  have inc : ∀ᶠ i in atTop, T ⊆ s (f i) :=
    (eventually_all_finset _).mpr (fun q mq => (st q).mono (fun _ h => h.mpr (rep ▸ mq)))
  obtain ⟨i,sub,hi⟩ := (inc.and (eventually_ge_atTop (T.sup id+1))).exists
  have small : T ⊆ range (f i) := by
    intro q m
    have b := le_sup (f:=id) m
    have ge : i ≤ f i := mono.id_le i
    apply mem_range.mpr
    exact (Nat.lt_of_le_of_lt b (Nat.lt_succ_self _)).trans_le (hi.trans ge)
  exact (not_lt_of_ge (bad (f i) T sub small)) weight

private theorem shrink (S : Finset ℕ) :
    5001/5000 < ∏ q ∈ S, (1+5/(q:ℚ)) →
    ∃ T ⊆ S, (5001/5000 < ∏ q ∈ T, (1+5/(q:ℚ))) ∧
      ∀ p ∈ T, (∏ q ∈ T.erase p, (1+5/(q:ℚ))) ≤ 5001/5000 := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  ·
    intro weight
    by_cases drop : ∃ p ∈ S, 5001/5000 < ∏ q ∈ S.erase p, (1+5/(q:ℚ))
    · obtain ⟨p,mp,wp⟩ := drop
      obtain ⟨T,sub,t,f⟩ := ih (S.erase p) (Finset.erase_ssubset mp) wp
      exact ⟨T,sub.trans (erase_subset ..),t,f⟩
    · push Not at drop
      exact ⟨S,Subset.rfl,weight,drop⟩

-- Simultaneous growth of the 2-adic exponent and a fixed kernel exponent.
def H1 : Prop :=
  ∀ T : Finset ℕ, (5001/5000 < ∏ q ∈ T, (1+5/(q:ℚ))) ∧
      (∀ r ∈ T, (∏ q ∈ T.erase r, (1+5/(q:ℚ))) ≤ 5001/5000) →
    ∀ p ∈ T, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    T ⊆ S → min (padicValNat 2 n) (n.factorization p) ≤ L

-- The 2-adic exponent with the complete prime-power block on the kernel fixed.
def H2 : Prop :=
  ∀ T : Finset ℕ, (5001/5000 < ∏ q ∈ T, (1+5/(q:ℚ))) ∧
      (∀ r ∈ T, (∏ q ∈ T.erase r, (1+5/(q:ℚ))) ≤ 5001/5000) →
    ∀ c : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    T ⊆ S → (∏ p ∈ T, p ^ n.factorization p) = c → padicValNat 2 n ≤ A

section

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  classical
  intro h₁ h₂
  let F (n : ℕ) (S : Finset ℕ) : Prop :=
    (Erdos1052.IsUnitaryPerfect n) ∧
    (¬ Squarefree (n / 2 ^ padicValNat 2 n)) ∧
    ((∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)) ∧
    ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)) ∧
    (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
    (4 ∣ padicValNat 2 n) ∧
    (3 ∣ n) ∧
    (5 ∣ n) ∧
    (7 ∣ n) ∧
    (19 ∣ n) ∧
    ((∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z))) ∧
    (16 ∣ padicValNat 2 n) ∧
    (padicValNat 2 n % 64 ≠ 32) ∧
    (31 ∣ n) ∧
    ((∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)) ∧
    (223 ∣ n) ∧
    (607 ∣ n) ∧
    (48 ≤ padicValNat 2 n) ∧
    (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
  let good (T : Finset ℕ) : Prop := (5001/5000 < ∏ q ∈ T, (1+5/(q:ℚ))) ∧
      (∀ r ∈ T, (∏ q ∈ T.erase r, (1+5/(q:ℚ))) ≤ 5001/5000)
  have fixed (T : Finset ℕ) : ∃ A : ℕ, ∀ n S, F n S → T ⊆ S → good T →
      padicValNat 2 n ≤ A := by
    by_cases ok : good T
    · have point (p : ℕ) : ∃ L : ℕ, ∀ n S, F n S → T ⊆ S → p ∈ T →
          min (padicValNat 2 n) (n.factorization p) ≤ L := by
        by_cases mp : p ∈ T
        · obtain ⟨L,b⟩ := h₁ T ok p mp
          refine ⟨L,?_⟩
          rintro n S ⟨u, nsq, spec, ad, thin, d4, d3, d5, d7, d19, res, d16, r64, d31, white, d223, d607, lo, thick⟩ sub _
          exact b n u nsq S spec ad thin d4 d3 d5 d7 d19 res d16 r64 d31 white d223 d607 lo thick sub
        · exact ⟨0,fun _ _ _ _ m => (mp m).elim⟩
      choose b hb using point
      let L := T.sup b
      let C := ∏ p ∈ T, (p+1)^L
      choose g hg using h₂ T ok
      refine ⟨max L ((range (C+1)).sup g),?_⟩
      intro n S hn sub _
      by_cases small : padicValNat 2 n ≤ L
      · exact small.trans (le_max_left ..)
      · have cap (p : ℕ) (mp : p ∈ T) : n.factorization p ≤ L := by
          have h := (hb p n S hn sub mp).trans (le_sup (f:=b) mp)
          change min (padicValNat 2 n) (n.factorization p) ≤ L at h
          omega
        let c := ∏ p ∈ T, p ^ n.factorization p
        have leC : c ≤ C := by
          apply Finset.prod_le_prod'
          intro p mp
          exact (Nat.pow_le_pow_left (Nat.le_succ p) _).trans
            (Nat.pow_le_pow_right (by omega) (cap p mp))
        have mc : c ∈ range (C+1) := mem_range.mpr (by omega)
        obtain ⟨u, nsq, spec, ad, thin, d4, d3, d5, d7, d19, res, d16, r64, d31, white, d223, d607, lo, thick⟩ := hn
        exact (hg c n u nsq S spec ad thin d4 d3 d5 d7 d19 res d16 r64 d31 white d223 d607 lo thick sub rfl).trans
          ((le_sup (f:=g) mc).trans (le_max_right ..))
    · exact ⟨0,fun _ _ _ _ impossible => (ok impossible).elim⟩
  choose bound valid using fixed
  obtain ⟨B,menu⟩ := finite_kernels
  refine ⟨(range B).powerset.sup bound,?_⟩
  intro n u nsq S spec ad thin d4 d3 d5 d7 d19 res d16 r64 d31 white d223 d607 lo thick
  have prime (q : ℕ) (m : q ∈ S) : q.Prime ∧ 2 < q :=
    ⟨((spec q).mp m).1,by have := (ad q m).1; omega⟩
  obtain ⟨U,us,ub,w⟩ := menu S (rank_bound S ad thin thick) prime thick
  obtain ⟨T,tu,wt,minimal⟩ := shrink U w
  exact (valid T n S ⟨u, nsq, spec, ad, thin, d4, d3, d5, d7, d19, res, d16, r64, d31, white, d223, d607, lo, thick⟩ (tu.trans us) ⟨wt,minimal⟩).trans
    (le_sup (f:=bound) (mem_powerset.mpr (tu.trans ub)))

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3
