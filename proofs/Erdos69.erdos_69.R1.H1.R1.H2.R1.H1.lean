import OMAReductions.R_Erdos69_erdos_69_R1_H1_R1_H2_R1
import Mathlib


/-! A finite Chinese remainder count, truncation of a characteristic function, and
a scalar cutoff estimate give the empirical prime-divisibility comparison.
The k-th elementary symmetric remainder is at most the k-th power of the
reciprocal prime mass divided by k factorial. The other error counts residue
classes in a progression and does not grow with its length. -/

open Filter Finset Real
open Complex (I norm_exp_ofReal_mul_I norm_real exp_sum ofReal_mul ofReal_ofNat)
open Nat (primesLE)
namespace OMA.R_Erdos69_erdos_69_R1_H1_R1_H2_R1_H1_R1

/-- Every simultaneous choice of residues occurs with endpoint discrepancy at most one. -/
def H1 : Prop :=
  ∀ (x Q b : ℕ) (J : Finset ℕ) (h : ℕ → ℤ),
    let N := (Icc (x/2) x).filter fun n => n%Q=b%Q
    0 < Q → (∀ p ∈ J, Nat.Prime p ∧ ¬p ∣ Q) →
    |(((N.filter fun (n : ℕ) => ∀ p ∈ J, (p:ℤ) ∣ (n:ℤ)+h p).card : ℝ) -
      N.card / (∏ p ∈ J, (p:ℝ)))| ≤ 1

/-- Finite truncation at order k for distinct residue classes and unit complex phases. -/
def H2 : Prop :=
  let phase (t : ℝ) := Complex.exp ((2*Real.pi*t : ℝ)*I)
  ∀ (N P : Finset ℕ) (S : Finset (Finset ℕ × ℕ)) (r : Finset ℕ × ℕ → ℤ)
    (t : Finset ℕ × ℕ → ℝ) (C : ℝ) (k : ℕ), 0 < k → 0 < C →
    (∀ p ∈ P, Nat.Prime p) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ p ∈ P, ¬(p:ℤ) ∣ r a - r b) →
    (∑ a ∈ S, ‖phase (t a) - 1‖) ≤ C →
    (∀ J ⊆ P, ∀ h : ℕ → ℤ,
      |(((N.filter fun (n : ℕ) => ∀ p ∈ J, (p:ℤ) ∣ (n:ℤ)+h p).card : ℝ) -
        N.card / (∏ p ∈ J, (p:ℝ)))| ≤ 1) →
    ‖(∑ n ∈ N, phase (∑ a ∈ S, t a *
      ((P.filter fun (p : ℕ) => (p:ℤ) ∣ (n:ℤ)+r a).card : ℝ))) -
      (N.card:ℂ) * ∏ p ∈ P, (1+(∑ a ∈ S, (phase (t a)-1))/(p:ℂ))‖ ≤
      N.card * (2 * (C*(∑ p ∈ P, (1:ℝ)/p))^k / k.factorial) +
        2*((1+C)*(1+(P.card:ℝ)))^k

/-- Uniform cutoff for two scalar error terms. A sufficiently large constant times
log log x works by the factorial bound and Mertens' upper estimate. -/
def H3 : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ x : ℕ in atTop,
    ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ (p:ℝ) ≤ (x:ℝ)^(1/log (log x)^2)) →
    ∃ k : ℕ, 0 < k ∧ 2*(C*(∑ p ∈ P, (1:ℝ)/p))^k / k.factorial < 1/16 ∧
      2*((1+C)*(1+(P.card:ℝ)))^k < sqrt x / 128

theorem main : H1 → H2 → H3 → OMA.R_Erdos69_erdos_69_R1_H1_R1_H2_R1.H1 := by
  intro hcrt hfinite hscale
  intro q hq
  let C : ℝ := 2*Real.pi*q
  have pos : 0 < C := by dsimp [C]; positivity
  filter_upwards [hscale C pos,eventually_ge_atTop 1] with x hcut hx
  dsimp only
  intro Q b S r w P hQ hsize hp hsep hw
  let N := (Icc (x/2) x).filter fun n => n%Q=b%Q
  let phase (t : ℝ) := Complex.exp ((2*Real.pi*t : ℝ)*I)
  obtain ⟨k,hk,herr,hend⟩ := hcut P (fun p h => ⟨(hp p h).1,(hp p h).2.2⟩)
  have hnorm : (∑ a ∈ S, ‖phase (q*w a)-1‖) ≤ C := by
    calc
      _ ≤ ∑ a ∈ S, C*|w a| := by
        apply sum_le_sum
        intro a _
        have z := norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*(q*w a))
        simpa only [phase,mul_comm I,norm_eq_abs,abs_mul,abs_of_pos pi_pos,
          abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q),abs_of_pos (by norm_num : (0:ℝ)<2),C,mul_assoc] using z
      _ = C*(∑ a ∈ S, |w a|) := (mul_sum ..).symm
      _ ≤ C := by nlinarith
  have he := hfinite N P S r (fun a => q*w a) C k hk pos (fun p h => (hp p h).1) hsep hnorm
    (fun J hJ h => hcrt x Q b J h hQ (fun p h => ⟨(hp p (hJ h)).1,(hp p (hJ h)).2.1⟩))
  let Z := ∑ n ∈ N, phase (q*∑ a ∈ S, w a * ((P.filter fun (p : ℕ) => (p:ℤ) ∣ (n:ℤ)+r a).card : ℝ))
  let B := ∏ p ∈ P, (1+(∑ a ∈ S, (phase (q*w a)-1))/(p:ℂ))
  have hz : ‖Z - (N.card:ℂ)*B‖ ≤ (N.card:ℝ) *
      (2*(C*(∑ p ∈ P,(1:ℝ)/p))^k/k.factorial) + 2*((1+C)*(1+(P.card:ℝ)))^k := by
    simpa only [Z,B,phase,mul_sum,mul_assoc] using he
  have nx : 0 < (x:ℝ) := by exact_mod_cast (show 0<x by omega)
  change sqrt x ≤ 8*(N.card:ℝ) at hsize
  have nc : 0 < (N.card:ℝ) := by linarith [sqrt_pos.2 nx]
  have hz' := hz.trans_lt (add_lt_add (mul_lt_mul_of_pos_left herr nc) hend)
  have tr := norm_add_le (Z-(N.card:ℂ)*B) ((N.card:ℂ)*B)
  rw [sub_add_cancel,norm_mul,Complex.norm_natCast] at tr
  change ‖Z‖ < (N.card:ℝ)*(‖B‖+1/8)
  nlinarith

end OMA.R_Erdos69_erdos_69_R1_H1_R1_H2_R1_H1_R1



/-! Index the progression by an initial interval. Each selected prime then
prescribes one index residue, and the Chinese remainder theorem combines
them. A single residue class in an initial interval has discrepancy at most one. -/
namespace Progression69
open Finset

lemma simultaneous (J : Finset ℕ) (hp : ∀ p ∈ J, Nat.Prime p) (i z : ℕ) :
    i ≡ z [MOD ∏ p ∈ J,p] ↔ ∀ p ∈ J, i ≡ z [MOD p] := by
  induction J using Finset.induction_on with
  | empty => simp [Nat.ModEq] <;> omega
  | @insert p J hnot ih =>
    have pj : ∀ q ∈ J, Nat.Prime q := fun q h => hp q (mem_insert_of_mem h)
    have pp := hp p (mem_insert_self ..)
    have cop : Nat.Coprime p (∏ q ∈ J,q) := Nat.coprime_prod_right_iff.mpr
      (fun q h => (Nat.coprime_primes pp (pj q h)).mpr (fun e => hnot (e ▸ h)))
    rw [prod_insert hnot,← Nat.modEq_and_modEq_iff_modEq_mul cop,ih pj]
    simp

lemma residue_count (a Q k : ℕ) (h : ℕ → ℤ) (J : Finset ℕ)
    (hp : ∀ p ∈ J, Nat.Prime p ∧ ¬ p ∣ Q) :
    |((((range k).filter fun i => ∀ p ∈ J, (p:ℤ) ∣ ((a+Q*i:ℕ):ℤ)+h p).card : ℝ) -
      k/(∏ p ∈ J,(p:ℝ)))| ≤ 1 := by
  classical
  let v (p : ℕ) := ((-((a : ZMod p)+(h p : ZMod p))) * (Q : ZMod p)⁻¹).val
  obtain ⟨z,hz⟩ := Nat.chineseRemainderOfFinset v id J (fun p h => (hp p h).1.ne_zero)
    (fun p h q k ne => (Nat.coprime_primes (hp p h).1 (hp q k).1).mpr ne)
  let m := ∏ p ∈ J,p
  have hm : 0 < m := prod_pos fun p h => (hp p h).1.pos
  have eqp (i p : ℕ) (hmem : p ∈ J) :
      (p:ℤ) ∣ ((a+Q*i:ℕ):ℤ)+h p ↔ i ≡ z [MOD p] := by
    letI : Fact p.Prime := ⟨(hp p hmem).1⟩
    have nz : (Q : ZMod p) ≠ 0 := fun e => (hp p hmem).2 ((ZMod.natCast_eq_zero_iff ..).mp e)
    have rz : (z : ZMod p) = -((a : ZMod p)+(h p : ZMod p)) / (Q : ZMod p) :=
      by simpa only [div_eq_mul_inv] using ((ZMod.natCast_eq_natCast_iff ..).mpr (hz p hmem)).trans (ZMod.natCast_zmod_val _)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.natCast_eq_natCast_iff,rz,eq_div_iff nz]
    push_cast
    constructor <;> intro he <;> linear_combination he
  have sets : ((range k).filter fun i => ∀ p ∈ J, (p:ℤ) ∣ ((a+Q*i:ℕ):ℤ)+h p) =
      (range k).filter fun i => i ≡ z [MOD m] := by
    ext i
    simp only [mem_filter, and_congr_right_iff]
    intro _
    rw [simultaneous _ (fun p h => (hp p h).1)]
    exact forall_congr' fun p => forall_congr' fun hp => eqp i p hp
  rw [sets,← Nat.count_eq_card_filter_range,Nat.count_modEq_card _ hm]
  have prodcast : ∏ p ∈ J,(p:ℝ) = (m:ℝ) := by simp [m]
  rw [prodcast]
  have mr : (0:ℝ) < m := by exact_mod_cast hm
  have rem := Nat.mod_lt k hm
  have qlo : m*(k/m) ≤ k := Nat.mul_div_le k m
  have qhi : k ≤ m*(k/m+1) := by have := Nat.mod_add_div k m; rw [Nat.mul_add,Nat.mul_one]; omega
  have lo : ((k/m : ℕ):ℝ) ≤ (k:ℝ)/m := (le_div_iff₀ mr).mpr (by exact_mod_cast (Nat.mul_comm .. ▸ qlo : (k/m)*m ≤ k))
  have hi : (k:ℝ)/m ≤ ((k/m : ℕ):ℝ)+1 := (div_le_iff₀ mr).mpr (by exact_mod_cast (Nat.mul_comm .. ▸ qhi : k ≤ (k/m+1)*m))
  split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

end Progression69

private theorem h1 : OMA.R_Erdos69_erdos_69_R1_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro x Q b J h
  let N := (Icc (x/2) x).filter fun n => n%Q=b%Q
  change 0 < Q → _ → |((N.filter _).card : ℝ) - N.card / _| ≤ 1
  intro hQ hp
  by_cases empty : N.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp empty]; simp
  let a := N.min' empty
  let z := N.max' empty
  have ha : a ∈ N := min'_mem _ _
  have hz : z ∈ N := max'_mem _ _
  have ar := mem_filter.mp ha
  have zr := mem_filter.mp hz
  let k := (z-a)/Q+1
  let f (i : ℕ) := a+Q*i
  have inj : Function.Injective f := fun i j he => Nat.eq_of_mul_eq_mul_left hQ (Nat.add_left_cancel he)
  have eq : N = (range k).image f := by
    ext n
    constructor
    · intro hn
      have an : a ≤ n := min'_le _ _ hn
      have nz : n ≤ z := le_max' _ _ hn
      have md : a ≡ n [MOD Q] := ar.2.trans (mem_filter.mp hn).2.symm
      obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' an).mp md
      refine mem_image.mpr ⟨i,mem_range.mpr ?_,?_⟩
      · apply Nat.lt_succ_of_le
        apply (Nat.le_div_iff_mul_le hQ).mpr
        rw [Nat.mul_comm,← hi]; omega
      · dsimp [f]; omega
    · intro hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      have ik := mem_range.mp hi
      change i < (z-a)/Q+1 at ik
      have bound := (Nat.le_div_iff_mul_le hQ).mp (show i ≤ (z-a)/Q by omega)
      have ax := mem_Icc.mp ar.1
      have zx := mem_Icc.mp zr.1
      have az : a ≤ z := le_max' _ _ ha
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨by dsimp [f]; omega,by dsimp [f]; rw [Nat.mul_comm Q i]; omega⟩,?_⟩
      simpa [f,Nat.add_mod] using ar.2
  rw [eq,filter_image,card_image_of_injective _ inj,card_image_of_injective _ inj,card_range]
  exact Progression69.residue_count a Q k h J hp


/-! Product truncation, elementary symmetric sums and local phase estimates adapt
@chris01-dev's merged Erdős 69 proof (PR 3926, commit 9e8500b).
The conditional moment induction below applies to arbitrary finite samples with
unit discrepancy. The resulting estimate bounds the complex difference itself. -/
namespace FiniteSieve
open Finset

lemma pc_insert {R : Type*} [CommSemiring R] (f : ℕ → R) (s : Finset ℕ) (a : ℕ) (ha : a ∉ s)
    (j : ℕ) :
    ∑ D ∈ (insert a s).powersetCard (j + 1), ∏ i ∈ D, f i
      = ∑ D ∈ s.powersetCard (j + 1), ∏ i ∈ D, f i
        + f a * ∑ D ∈ s.powersetCard j, ∏ i ∈ D, f i := by
  classical
  rw [powersetCard_succ_insert ha, sum_union, sum_image, mul_sum]
  · congr 1
    refine sum_congr rfl fun D hD => ?_
    have haD : a ∉ D := fun h => ha ((mem_powersetCard.mp hD).1 h)
    rw [prod_insert haD]
  · intro D hD D' hD' h
    have haD : a ∉ D := fun h => ha ((mem_powersetCard.mp hD).1 h)
    have haD' : a ∉ D' := fun h => ha ((mem_powersetCard.mp hD').1 h)
    have := congrArg (fun t => t.erase a) h
    simpa [erase_insert haD, erase_insert haD'] using this
  · rw [disjoint_left]
    intro D hD hD'
    obtain ⟨D0, _, rfl⟩ := mem_image.mp hD'
    exact ha ((mem_powersetCard.mp hD).1 (mem_insert_self a D0))

lemma pc_zero {R : Type*} [CommSemiring R] (f : ℕ → R) (s : Finset ℕ) :
    ∑ D ∈ s.powersetCard 0, ∏ i ∈ D, f i = 1 := by
  simp

/-- Truncating the expansion of a product of unimodular-bounded factors `1 + g i` at subsets of
size `M`: the error is at most the sum over subsets of size `M + 1` of the products of norms. -/
lemma prod_trunc (g : ℕ → ℂ) (s : Finset ℕ) (hg : ∀ i ∈ s, ‖1 + g i‖ ≤ 1) :
    ∀ M : ℕ, ‖∏ i ∈ s, (1 + g i)
        - ∑ j ∈ range (M + 1), ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i‖
      ≤ ∑ D ∈ s.powersetCard (M + 1), ∏ i ∈ D, ‖g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro M
    have h1 : ∑ j ∈ range (M + 1), ∑ D ∈ (∅ : Finset ℕ).powersetCard j, ∏ i ∈ D, g i
        = 1 := by
      rw [sum_range_succ', sum_eq_zero]
      · simp
      · intro j _
        rw [powersetCard_eq_empty.mpr (by simp)]
        simp
    rw [h1, prod_empty, sub_self, norm_zero]
    exact sum_nonneg fun D _ => prod_nonneg fun i _ => norm_nonneg _
  | insert a s ha ih =>
    have ih' := ih (fun i hi => hg i (mem_insert_of_mem hi))
    have hprod1 : ‖∏ i ∈ s, (1 + g i)‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one (fun _ _ => norm_nonneg _)
        (fun i hi => hg i (mem_insert_of_mem hi))
    intro M
    rw [prod_insert ha, pc_insert (fun i => ‖g i‖) s a ha M]
    -- the truncated sum for the larger set
    have hT : ∑ j ∈ range (M + 1), ∑ D ∈ (insert a s).powersetCard j, ∏ i ∈ D, g i
        = ∑ j ∈ range (M + 1), ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i
          + g a * ∑ j ∈ range M, ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i := by
      rw [sum_range_succ', sum_range_succ' _ M, pc_zero, pc_zero, mul_sum,
        sum_congr rfl (fun j _ => pc_insert g s a ha j), sum_add_distrib]
      ring
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM
      have hT0 : ∑ j ∈ range (0 + 1), ∑ D ∈ (insert a s).powersetCard j, ∏ i ∈ D, g i
          = 1 := by simp
      have hT0' : ∑ j ∈ range (0 + 1), ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i = 1 := by
        simp
      rw [hT0]
      have e : (1 + g a) * ∏ i ∈ s, (1 + g i) - 1
          = (∏ i ∈ s, (1 + g i) - 1) + g a * ∏ i ∈ s, (1 + g i) := by ring
      rw [e]
      have h0 := ih' 0
      rw [hT0'] at h0
      have h1 : ‖g a * ∏ i ∈ s, (1 + g i)‖ ≤ ‖g a‖ * 1 := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hprod1 (norm_nonneg _)
      rw [pc_zero]
      calc ‖(∏ i ∈ s, (1 + g i) - 1) + g a * ∏ i ∈ s, (1 + g i)‖
          ≤ ‖∏ i ∈ s, (1 + g i) - 1‖ + ‖g a * ∏ i ∈ s, (1 + g i)‖ := norm_add_le _ _
        _ ≤ _ := add_le_add h0 h1
    · obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      rw [hT]
      have e : (1 + g a) * ∏ i ∈ s, (1 + g i)
          - (∑ j ∈ range (M' + 1 + 1), ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i
            + g a * ∑ j ∈ range (M' + 1), ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i)
          = (∏ i ∈ s, (1 + g i)
              - ∑ j ∈ range (M' + 1 + 1), ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i)
            + g a * (∏ i ∈ s, (1 + g i)
              - ∑ j ∈ range (M' + 1), ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i) := by ring
      rw [e]
      have h1 := ih' (M' + 1)
      have h2 := ih' M'
      calc ‖(∏ i ∈ s, (1 + g i)
              - ∑ j ∈ range (M' + 1 + 1), ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i)
            + g a * (∏ i ∈ s, (1 + g i)
              - ∑ j ∈ range (M' + 1), ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i)‖
          ≤ ‖∏ i ∈ s, (1 + g i)
              - ∑ j ∈ range (M' + 1 + 1), ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i‖
            + ‖g a * (∏ i ∈ s, (1 + g i)
              - ∑ j ∈ range (M' + 1), ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i)‖ :=
            norm_add_le _ _
        _ ≤ _ := by
            rw [norm_mul]
            exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

lemma pow_succ_add_le (p x : ℝ) (hp : 0 ≤ p) (hx : 0 ≤ x) (n : ℕ) :
    p ^ (n + 1) + (n + 1) * (x * p ^ n) ≤ (p + x) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (p + x) ^ (n + 1 + 1) = (p + x) ^ (n + 1) * (p + x) := pow_succ _ _
    have h2 : (p ^ (n + 1) + (n + 1) * (x * p ^ n)) * (p + x)
        ≤ (p + x) ^ (n + 1) * (p + x) := mul_le_mul_of_nonneg_right ih (by linarith)
    have h3 : p ^ (n + 1 + 1) + ((n + 1 : ℕ) + 1 : ℝ) * (x * p ^ (n + 1))
        ≤ (p ^ (n + 1) + (n + 1) * (x * p ^ n)) * (p + x) := by
      have e : (p ^ (n + 1) + (n + 1) * (x * p ^ n)) * (p + x)
          - (p ^ (n + 1 + 1) + ((n + 1 : ℕ) + 1 : ℝ) * (x * p ^ (n + 1)))
          = (n + 1) * (x ^ 2 * p ^ n) := by
        push_cast
        ring
      have h0 : (0 : ℝ) ≤ (n + 1) * (x ^ 2 * p ^ n) := by positivity
      linarith
    rw [h1]
    exact h3.trans h2

/-- Elementary symmetric sums are at most the power of the sum divided by the factorial. -/
lemma esymm_le (x : ℕ → ℝ) (s : Finset ℕ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∀ j : ℕ, (j.factorial : ℝ) * ∑ D ∈ s.powersetCard j, ∏ i ∈ D, x i ≤ (∑ i ∈ s, x i) ^ j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [powersetCard_eq_empty.mpr (by simpa using hj)]
      simp
  | insert a s ha ih =>
    have ih' := ih (fun i hi => hx i (mem_insert_of_mem hi))
    have hxa : 0 ≤ x a := hx a (mem_insert_self a s)
    have hp : 0 ≤ ∑ i ∈ s, x i :=
      sum_nonneg fun i hi => hx i (mem_insert_of_mem hi)
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [pc_insert x s a ha j', sum_insert ha]
      have h1 := ih' (j' + 1)
      have h2 := ih' j'
      have hfac : ((j' + 1).factorial : ℝ) = (j' + 1) * (j'.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have h3 : ((j' + 1).factorial : ℝ) * (x a * ∑ D ∈ s.powersetCard j', ∏ i ∈ D, x i)
          ≤ (j' + 1) * (x a * (∑ i ∈ s, x i) ^ j') := by
        rw [hfac]
        have : (j' + 1 : ℝ) * (j'.factorial : ℝ) * (x a * ∑ D ∈ s.powersetCard j', ∏ i ∈ D, x i)
            = (j' + 1) * (x a * ((j'.factorial : ℝ) * ∑ D ∈ s.powersetCard j', ∏ i ∈ D, x i)) := by
          ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hxa) (by positivity)
      have h4 := pow_succ_add_le (∑ i ∈ s, x i) (x a) hp hxa j'
      rw [mul_add, add_comm (x a) (∑ i ∈ s, x i)]
      linarith

private def counts (N D : Finset ℕ) (w : ℝ) : Prop :=
  ∀ J ⊆ D, ∀ h : ℕ → ℤ, |(((N.filter fun (n : ℕ) => ∀ p ∈ J, (p:ℤ) ∣ (n:ℤ)+h p).card : ℝ)
    - w / (∏ p ∈ J, (p:ℝ)))| ≤ 1

private lemma moments {𝕜 : Type*} [RCLike 𝕜] (S : Finset (Finset ℕ × ℕ))
    (r : Finset ℕ × ℕ → ℤ) (γ : Finset ℕ × ℕ → 𝕜) (D : Finset ℕ) :
    ∀ (N : Finset ℕ) (w : ℝ), counts N D w →
    ‖∑ n ∈ N, ∏ p ∈ D, ∑ a ∈ S, γ a * (if (p:ℤ) ∣ (n:ℤ)+r a then (1:𝕜) else 0)
      - (w:𝕜) * ∏ p ∈ D, ((∑ a ∈ S, γ a)/(p:𝕜))‖ ≤ (∑ a ∈ S, ‖γ a‖)^D.card := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    intro N w h
    have hh := h ∅ (by simp) 0
    simp only [prod_empty, sum_const, nsmul_eq_mul, mul_one, card_empty, pow_zero]
    rw [show (N.card:𝕜) - (w:𝕜) = (((N.card:ℝ)-w:ℝ):𝕜) by push_cast; rfl,
      RCLike.norm_ofReal]
    simpa using hh
  | insert a D ha ih =>
    intro N w h
    let Q (α : Finset ℕ × ℕ) := N.filter fun n : ℕ => (a:ℤ) ∣ (n:ℤ)+r α
    have cond (α : Finset ℕ × ℕ) : counts (Q α) D (w/a) := by
      intro J hJ v
      have haJ : a ∉ J := fun h => ha (hJ h)
      let u (p : ℕ) := if p=a then r α else v p
      have eq : (Q α).filter (fun (n : ℕ) => ∀ p ∈ J, (p:ℤ) ∣ (n:ℤ)+v p) =
          N.filter (fun (n : ℕ) => ∀ p ∈ insert a J, (p:ℤ) ∣ (n:ℤ)+u p) := by
        ext n
        simp only [Q,mem_filter,forall_mem_insert]
        have hv (p) (hp : p ∈ J) : u p = v p := by
          have hne : p ≠ a := fun e => haJ (e ▸ hp)
          simp [u,hne]
        simp only [u,if_pos rfl] at *
        constructor
        · rintro ⟨⟨hn,hm⟩,hs⟩
          exact ⟨hn,hm,fun p hp => (hv p hp).symm ▸ hs p hp⟩
        · rintro ⟨hn,hm,hs⟩
          exact ⟨⟨hn,hm⟩,fun p hp => (hv p hp) ▸ hs p hp⟩
      rw [eq, div_div]
      have hh := h (insert a J) (insert_subset_insert a hJ) u
      rwa [prod_insert haJ] at hh
    have hsplit : ∑ n ∈ N, ∏ ℓ ∈ insert a D, ∑ α ∈ S, γ α * (if (ℓ:ℤ) ∣ (n:ℤ)+r α then (1:𝕜) else 0)
        = ∑ α ∈ S, γ α * ∑ n ∈ Q α, ∏ ℓ ∈ D, ∑ β ∈ S, γ β * (if (ℓ:ℤ) ∣ (n:ℤ)+r β then (1:𝕜) else 0) := by
      have h1 : ∀ n : ℕ,
          ∏ ℓ ∈ insert a D, ∑ α ∈ S, γ α * (if (ℓ : ℤ) ∣ (n : ℤ) + r α then (1 : 𝕜) else 0)
          = ∑ α ∈ S, γ α * ((if (a : ℤ) ∣ (n : ℤ) + r α then (1 : 𝕜) else 0)
            * ∏ ℓ ∈ D, ∑ β ∈ S, γ β * (if (ℓ : ℤ) ∣ (n : ℤ) + r β then (1 : 𝕜) else 0)) := by
        intro n
        rw [prod_insert ha, sum_mul]
        refine sum_congr rfl fun α _ => ?_
        ring
      rw [sum_congr rfl (fun n _ => h1 n), sum_comm]
      refine sum_congr rfl fun α _ => ?_
      conv_lhs => rw [← mul_sum]
      conv_rhs => rw [show Q α = N.filter (fun n : ℕ => (a:ℤ) ∣ (n:ℤ)+r α) from rfl, sum_filter]
      congr 1
      refine sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    have hmain : (w:𝕜) * ∏ ℓ ∈ insert a D, ((∑ β ∈ S, γ β)/(ℓ:𝕜))
        = ∑ α ∈ S, γ α * (((w/(a:ℝ):ℝ):𝕜) * ∏ ℓ ∈ D, ((∑ β ∈ S, γ β)/(ℓ:𝕜))) := by
      rw [prod_insert ha, ← sum_mul]
      push_cast
      ring
    rw [hsplit,hmain,← sum_sub_distrib]
    calc
      _ ≤ ∑ α ∈ S, ‖γ α‖ * (∑ β ∈ S, ‖γ β‖)^D.card := by
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro α _
        rw [← mul_sub,norm_mul]
        exact mul_le_mul_of_nonneg_left (ih (Q α) (w/a) (cond α)) (norm_nonneg _)
      _ = _ := by rw [←sum_mul,card_insert_of_notMem ha,pow_succ]; ring

lemma local_factor (S : Finset (Finset ℕ × ℕ)) (r : Finset ℕ × ℕ → ℤ) (wt : Finset ℕ × ℕ → ℝ)
    (q : ℝ) (ℓ n : ℕ)
    (hsep : ∀ a ∈ S, ∀ c ∈ S, a ≠ c → ¬ (ℓ : ℤ) ∣ r a - r c) :
    Complex.exp (2 * Real.pi * I *
        ((q * ∑ a ∈ S, wt a * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℝ) else 0) : ℝ) : ℂ))
      = 1 + ∑ a ∈ S, (Complex.exp (2 * Real.pi * I * ((q * wt a : ℝ) : ℂ)) - 1)
          * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℂ) else 0) := by
  classical
  by_cases h : ∃ a ∈ S, (ℓ : ℤ) ∣ (n : ℤ) + r a
  · obtain ⟨a0, ha0, hact⟩ := h
    have hother : ∀ c ∈ S, c ≠ a0 → ¬ (ℓ : ℤ) ∣ (n : ℤ) + r c := by
      intro c hc hne hc'
      apply hsep a0 ha0 c hc (Ne.symm hne)
      have := dvd_sub hact hc'
      simpa using this
    have e1 : ∑ a ∈ S, wt a * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℝ) else 0) = wt a0 := by
      rw [sum_eq_single a0]
      · rw [if_pos hact, mul_one]
      · intro c hc hne
        rw [if_neg (hother c hc hne), mul_zero]
      · intro h
        exact absurd ha0 h
    have e2 : ∑ a ∈ S, (Complex.exp (2 * Real.pi * I * ((q * wt a : ℝ) : ℂ)) - 1)
          * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℂ) else 0)
        = Complex.exp (2 * Real.pi * I * ((q * wt a0 : ℝ) : ℂ)) - 1 := by
      rw [sum_eq_single a0]
      · rw [if_pos hact, mul_one]
      · intro c hc hne
        rw [if_neg (hother c hc hne), mul_zero]
      · intro h
        exact absurd ha0 h
    rw [e1, e2]
    ring
  · push Not at h
    have e1 : ∑ a ∈ S, wt a * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℝ) else 0) = 0 :=
      sum_eq_zero fun a ha => by rw [if_neg (h a ha), mul_zero]
    have e2 : ∑ a ∈ S, (Complex.exp (2 * Real.pi * I * ((q * wt a : ℝ) : ℂ)) - 1)
          * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℂ) else 0) = 0 :=
      sum_eq_zero fun a ha => by rw [if_neg (h a ha), mul_zero]
    rw [e1, e2]
    simp
lemma card_le_of_sep (S : Finset (Finset ℕ × ℕ)) (r : Finset ℕ × ℕ → ℤ) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (hsep : ∀ a ∈ S, ∀ c ∈ S, a ≠ c → ¬ (ℓ : ℤ) ∣ r a - r c) : S.card ≤ ℓ := by
  classical
  have hpos : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  have h := card_le_card_of_injOn (s := S) (t := range ℓ)
    (fun a => ((r a) % (ℓ : ℤ)).toNat) ?_ ?_
  · rwa [card_range] at h
  · intro a _
    rw [mem_coe, mem_range]
    have h1 := Int.emod_lt_of_pos (r a) hpos
    have h2 := Int.emod_nonneg (r a) hpos.ne'
    exact (Int.toNat_lt h2).mpr h1
  · intro a ha c hc heq
    by_contra hne
    apply hsep a (mem_coe.mp ha) c (mem_coe.mp hc) hne
    have h2a := Int.emod_nonneg (r a) hpos.ne'
    have h2c := Int.emod_nonneg (r c) hpos.ne'
    have heq' : (r a) % (ℓ : ℤ) = (r c) % (ℓ : ℤ) := by
      have : (((r a) % (ℓ : ℤ)).toNat : ℤ) = (((r c) % (ℓ : ℤ)).toNat : ℤ) := by
        exact_mod_cast heq
      rwa [Int.toNat_of_nonneg h2a, Int.toNat_of_nonneg h2c] at this
    exact Int.modEq_iff_dvd.mp (show (r c) ≡ (r a) [ZMOD ℓ] from heq'.symm)
lemma model_le_one (S : Finset (Finset ℕ × ℕ)) (e : Finset ℕ × ℕ → ℂ) (he : ∀ a ∈ S, ‖e a‖ ≤ 1)
    (ℓ : ℕ) (hℓ : S.card ≤ ℓ) (hℓ0 : 0 < ℓ) :
    ‖1 + (∑ a ∈ S, (e a - 1)) / (ℓ : ℂ)‖ ≤ 1 := by
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ0
  have hℓC : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ0.ne'
  have e1 : 1 + (∑ a ∈ S, (e a - 1)) / (ℓ : ℂ)
      = ((((ℓ : ℝ) - S.card : ℝ) : ℂ) + ∑ a ∈ S, e a) / (ℓ : ℂ) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  rw [e1, norm_div, Complex.norm_natCast, div_le_one hℓR]
  have hcard : (S.card : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  calc ‖(((ℓ : ℝ) - S.card : ℝ) : ℂ) + ∑ a ∈ S, e a‖
      ≤ ‖(((ℓ : ℝ) - S.card : ℝ) : ℂ)‖ + ‖∑ a ∈ S, e a‖ := norm_add_le _ _
    _ ≤ ((ℓ : ℝ) - S.card) + S.card := by
        refine add_le_add ?_ ?_
        · rw [norm_real, norm_eq_abs, abs_of_nonneg (by linarith)]
        · calc ‖∑ a ∈ S, e a‖ ≤ ∑ a ∈ S, ‖e a‖ := norm_sum_le _ _
            _ ≤ ∑ _a ∈ S, (1 : ℝ) := sum_le_sum he
            _ = S.card := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ = ℓ := by ring

lemma phase_eq (θ : ℝ) : Complex.exp (2 * Real.pi * I * ((θ : ℝ) : ℂ))
    = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * I) := by
  congr 1
  push_cast
  ring

lemma phase_norm (θ : ℝ) : ‖Complex.exp (2 * Real.pi * I * ((θ : ℝ) : ℂ))‖ = 1 := by
  rw [phase_eq, norm_exp_ofReal_mul_I]

private lemma compare (N : Finset ℕ) (S : Finset (Finset ℕ × ℕ)) (r : Finset ℕ × ℕ → ℤ)
    (γ : Finset ℕ × ℕ → ℂ) (P : Finset ℕ) (M : ℕ) (hc : counts N P N.card)
    (hunit : ∀ n ∈ N, ∀ ℓ ∈ P,
      ‖1 + ∑ a ∈ S, γ a * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℂ) else 0)‖ ≤ 1)
    (hmodel : ∀ ℓ ∈ P, ‖1 + (∑ a ∈ S, γ a) / (ℓ : ℂ)‖ ≤ 1) :
    ‖(∑ n ∈ N, ∏ ℓ ∈ P, (1 + ∑ a ∈ S, γ a * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℂ) else 0)))
      - (N.card:ℂ) * ∏ ℓ ∈ P, (1 + (∑ a ∈ S, γ a) / (ℓ : ℂ))‖
      ≤ 2 * (N.card : ℝ) * ((∑ a ∈ S, ‖γ a‖) ^ (M+1) *
        ∑ D ∈ P.powersetCard (M+1), ∏ ℓ ∈ D, (1:ℝ)/ℓ)
        + ∑ j ∈ range (M+2), (P.card.choose j : ℝ) * (∑ a ∈ S, ‖γ a‖)^j := by
  classical
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ∑ a ∈ S, ‖γ a‖ := ⟨_, rfl⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℂ, Γ = ∑ a ∈ S, γ a := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ → ℂ, ∀ ℓ n,
      g ℓ n = ∑ a ∈ S, γ a * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℂ) else 0) :=
    ⟨_, fun _ _ => rfl⟩
  rw [← hG, ← hΓ]
  rw [← hΓ] at hmodel
  simp only [← hg] at hunit ⊢
  have hG0 : 0 ≤ G := by rw [hG]; exact sum_nonneg fun _ _ => norm_nonneg _
  have hΓG : ‖Γ‖ ≤ G := by rw [hΓ, hG]; exact norm_sum_le _ _
  have hNn : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have subcount (D : Finset ℕ) (hD : D ⊆ P) : counts N D N.card :=
    fun J hJ h => hc J (hJ.trans hD) h
  have hmom : ∀ D ⊆ P, ‖∑ n ∈ N, ∏ ℓ ∈ D, g ℓ n - (N.card : ℂ) * ∏ ℓ ∈ D, (Γ / (ℓ : ℂ))‖
      ≤ 1 * G ^ D.card := by
    intro D hD
    have hh := moments (𝕜:=ℂ) S r γ D N N.card (subcount D hD)
    simpa only [RCLike.ofReal_natCast,←hG,←hΓ,←hg,one_mul] using hh
  -- the real majorant
  have hmaj : ∀ D ⊆ P, ∑ n ∈ N, ∏ ℓ ∈ D, ‖g ℓ n‖
      ≤ (N.card : ℝ) * (G ^ D.card * ∏ ℓ ∈ D, (1 : ℝ) / ℓ) + 1 * G ^ D.card := by
    intro D hD
    have h := moments (𝕜:=ℝ) S r (fun a => ‖γ a‖) D N N.card (subcount D hD)
    simp only [RCLike.ofReal_real_eq_id, id_eq, norm_norm] at h
    rw [← hG] at h
    have hle : ∑ n ∈ N, ∏ ℓ ∈ D, ‖g ℓ n‖
        ≤ ∑ n ∈ N, ∏ ℓ ∈ D, ∑ a ∈ S, ‖γ a‖ * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℝ) else 0) := by
      refine sum_le_sum fun n _ => prod_le_prod (fun _ _ => norm_nonneg _) ?_
      intro ℓ _
      rw [hg]
      refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
      rw [norm_mul]
      split_ifs <;> simp
    have hprod : ∏ ℓ ∈ D, (G / (ℓ : ℝ)) = G ^ D.card * ∏ ℓ ∈ D, (1 : ℝ) / ℓ := by
      rw [← prod_const, ← prod_mul_distrib]
      refine prod_congr rfl fun ℓ _ => ?_
      ring
    rw [hprod, norm_eq_abs, abs_le] at h
    linarith [h.2]
  -- truncation for each n
  have htrunc : ∀ n ∈ N, ‖∏ ℓ ∈ P, (1 + g ℓ n)
      - ∑ j ∈ range (M + 1), ∑ D ∈ P.powersetCard j, ∏ ℓ ∈ D, g ℓ n‖
      ≤ ∑ D ∈ P.powersetCard (M + 1), ∏ ℓ ∈ D, ‖g ℓ n‖ := fun n hn =>
    prod_trunc (fun ℓ => g ℓ n) P (hunit n hn) M
  have htrunc' : ‖∏ ℓ ∈ P, (1 + Γ / (ℓ : ℂ))
      - ∑ j ∈ range (M + 1), ∑ D ∈ P.powersetCard j, ∏ ℓ ∈ D, (Γ / (ℓ : ℂ))‖
      ≤ ∑ D ∈ P.powersetCard (M + 1), ∏ ℓ ∈ D, ‖Γ / (ℓ : ℂ)‖ :=
    prod_trunc (fun ℓ => Γ / (ℓ : ℂ)) P hmodel M
  have hsub : ∀ j, ∀ D ∈ P.powersetCard j, D ⊆ P ∧ D.card = j :=
    fun j D hD => mem_powersetCard.mp hD
  -- bound on the model remainder
  have hmodrem : ∑ D ∈ P.powersetCard (M + 1), ∏ ℓ ∈ D, ‖Γ / (ℓ : ℂ)‖
      ≤ G ^ (M + 1) * ∑ D ∈ P.powersetCard (M + 1), ∏ ℓ ∈ D, (1 : ℝ) / ℓ := by
    rw [mul_sum]
    refine sum_le_sum fun D hD => ?_
    obtain ⟨_, hcard⟩ := hsub _ D hD
    rw [← hcard, ← prod_const, ← prod_mul_distrib]
    refine prod_le_prod (fun _ _ => norm_nonneg _) fun ℓ _ => ?_
    rw [norm_div, Complex.norm_natCast, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right hΓG (by positivity)
  -- bound on the summed remainders
  have hrem : ∑ n ∈ N, ∑ D ∈ P.powersetCard (M + 1), ∏ ℓ ∈ D, ‖g ℓ n‖
      ≤ (N.card : ℝ) * (G ^ (M + 1) * ∑ D ∈ P.powersetCard (M + 1), ∏ ℓ ∈ D, (1 : ℝ) / ℓ)
        + 1 * ((P.card.choose (M + 1) : ℝ) * G ^ (M + 1)) := by
    rw [sum_comm]
    calc ∑ D ∈ P.powersetCard (M + 1), ∑ n ∈ N, ∏ ℓ ∈ D, ‖g ℓ n‖
        ≤ ∑ D ∈ P.powersetCard (M + 1),
            ((N.card : ℝ) * (G ^ (M + 1) * ∏ ℓ ∈ D, (1 : ℝ) / ℓ) + 1 * G ^ (M + 1)) := by
          refine sum_le_sum fun D hD => ?_
          obtain ⟨hDP, hcard⟩ := hsub _ D hD
          have := hmaj D hDP
          rw [hcard] at this
          exact this
      _ = _ := by
          rw [sum_add_distrib, sum_const, card_powersetCard, nsmul_eq_mul,
            ← mul_sum, ← mul_sum]
          ring
  -- the error in the main terms
  have hθ : ‖∑ j ∈ range (M + 1), ∑ D ∈ P.powersetCard j,
        (∑ n ∈ N, ∏ ℓ ∈ D, g ℓ n - (N.card : ℂ) * ∏ ℓ ∈ D, (Γ / (ℓ : ℂ)))‖
      ≤ 1 * ∑ j ∈ range (M + 1), (P.card.choose j : ℝ) * G ^ j := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ D ∈ P.powersetCard j,
          ‖∑ n ∈ N, ∏ ℓ ∈ D, g ℓ n - (N.card : ℂ) * ∏ ℓ ∈ D, (Γ / (ℓ : ℂ))‖
        ≤ ∑ _D ∈ P.powersetCard j, 1 * G ^ j := by
          refine sum_le_sum fun D hD => ?_
          obtain ⟨hDP, hcard⟩ := hsub _ D hD
          have := hmom D hDP
          rw [hcard] at this
          exact this
      _ = 1 * ((P.card.choose j : ℝ) * G ^ j) := by
          rw [sum_const, card_powersetCard, nsmul_eq_mul]
          ring
  -- algebraic decomposition
  have hdecomp : ∑ n ∈ N, ∏ ℓ ∈ P, (1 + g ℓ n)
      = (N.card : ℂ) * ∏ ℓ ∈ P, (1 + Γ / (ℓ : ℂ))
        - (N.card : ℂ) * (∏ ℓ ∈ P, (1 + Γ / (ℓ : ℂ))
            - ∑ j ∈ range (M + 1), ∑ D ∈ P.powersetCard j, ∏ ℓ ∈ D, (Γ / (ℓ : ℂ)))
        + ∑ j ∈ range (M + 1), ∑ D ∈ P.powersetCard j,
            (∑ n ∈ N, ∏ ℓ ∈ D, g ℓ n - (N.card : ℂ) * ∏ ℓ ∈ D, (Γ / (ℓ : ℂ)))
        + ∑ n ∈ N, (∏ ℓ ∈ P, (1 + g ℓ n)
            - ∑ j ∈ range (M + 1), ∑ D ∈ P.powersetCard j, ∏ ℓ ∈ D, g ℓ n) := by
    have e1 : ∑ n ∈ N, ∑ j ∈ range (M + 1), ∑ D ∈ P.powersetCard j, ∏ ℓ ∈ D, g ℓ n
        = ∑ j ∈ range (M + 1), ∑ D ∈ P.powersetCard j, ∑ n ∈ N, ∏ ℓ ∈ D, g ℓ n := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
    have e2 : ∑ j ∈ range (M + 1), ∑ D ∈ P.powersetCard j,
          (∑ n ∈ N, ∏ ℓ ∈ D, g ℓ n - (N.card : ℂ) * ∏ ℓ ∈ D, (Γ / (ℓ : ℂ)))
        = ∑ j ∈ range (M + 1), ∑ D ∈ P.powersetCard j, ∑ n ∈ N, ∏ ℓ ∈ D, g ℓ n
          - (N.card : ℂ) * ∑ j ∈ range (M + 1), ∑ D ∈ P.powersetCard j,
              ∏ ℓ ∈ D, (Γ / (ℓ : ℂ)) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum, ← sum_sub_distrib]
    rw [e2, sum_sub_distrib, e1]
    ring
  have hn2 : ‖(N.card : ℂ) * (∏ ℓ ∈ P, (1 + Γ / (ℓ : ℂ))
        - ∑ j ∈ range (M + 1), ∑ D ∈ P.powersetCard j, ∏ ℓ ∈ D, (Γ / (ℓ : ℂ)))‖
      ≤ (N.card : ℝ) * (G ^ (M + 1) * ∑ D ∈ P.powersetCard (M + 1), ∏ ℓ ∈ D, (1 : ℝ) / ℓ) := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (htrunc'.trans hmodrem) hNn
  have hn4 : ‖∑ n ∈ N, (∏ ℓ ∈ P, (1 + g ℓ n)
        - ∑ j ∈ range (M + 1), ∑ D ∈ P.powersetCard j, ∏ ℓ ∈ D, g ℓ n)‖
      ≤ (N.card : ℝ) * (G ^ (M + 1) * ∑ D ∈ P.powersetCard (M + 1), ∏ ℓ ∈ D, (1 : ℝ) / ℓ)
        + 1 * ((P.card.choose (M + 1) : ℝ) * G ^ (M + 1)) :=
    ((norm_sum_le _ _).trans (sum_le_sum htrunc)).trans hrem
  have hchoose : ∑ j ∈ range (M + 2), (P.card.choose j : ℝ) * G ^ j
      = ∑ j ∈ range (M + 1), (P.card.choose j : ℝ) * G ^ j
        + (P.card.choose (M + 1) : ℝ) * G ^ (M + 1) := sum_range_succ _ _
  rw [hchoose]
  rw [hdecomp]
  have alg (A B E F : ℂ) : A-B+E+F-A = -B+E+F := by ring
  rw [alg]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (le_refl _)).trans
  rw [norm_neg]
  linarith


private lemma polynomial (v : ℝ) (hv : 0 ≤ v) (k : ℕ) :
    ∑ j ∈ range (k+1), v^j ≤ (1+v)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ (1+v), pow_succ v]
    have hh := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hv (show v ≤ 1+v by linarith) k) hv
    linarith

end FiniteSieve
open FiniteSieve Finset

private theorem h2 : OMA.R_Erdos69_erdos_69_R1_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  intro N P S r t C k hk hC hp hs hnorm hc
  let e (a : Finset ℕ × ℕ) := Complex.exp (((2*Real.pi*t a : ℝ):ℂ)*I)
  let γ (a : Finset ℕ × ℕ) := e a - 1
  let G := ∑ a ∈ S, ‖γ a‖
  have hG : G ≤ C := hnorm
  have hG0 : 0 ≤ G := sum_nonneg fun _ _ => norm_nonneg _
  have he (a) : ‖e a‖ = 1 := norm_exp_ofReal_mul_I _
  have sep (p) (hp' : p ∈ P) := fun a ha b hb hne => hs a ha b hb hne p hp'
  have model (p) (h : p ∈ P) : ‖1+(∑ a ∈ S, γ a)/(p:ℂ)‖ ≤ 1 :=
    model_le_one S e (fun a _ => (he a).le) p (card_le_of_sep S r p (hp p h).pos (sep p h)) (hp p h).pos
  let v (p n : ℕ) := ∑ a ∈ S, t a * (if (p:ℤ) ∣ (n:ℤ)+r a then (1:ℝ) else 0)
  have localEq (p) (h : p ∈ P) (n) :
      Complex.exp (((2*Real.pi*v p n : ℝ):ℂ)*I) =
        1+∑ a ∈ S, γ a * (if (p:ℤ) ∣ (n:ℤ)+r a then (1:ℂ) else 0) := by
    simpa only [one_mul,phase_eq,v,e,γ] using local_factor S r t 1 p n (sep p h)
  have hu (n : ℕ) (_ : n ∈ N) (p) (h : p ∈ P) :
      ‖1+∑ a ∈ S, γ a * (if (p:ℤ) ∣ (n:ℤ)+r a then (1:ℂ) else 0)‖ ≤ 1 := by
    rw [←localEq p h n,norm_exp_ofReal_mul_I]
  have ex (n : ℕ) :
      Complex.exp (((2*Real.pi*(∑ a ∈ S, t a *
        ((P.filter fun (p : ℕ) => (p:ℤ) ∣ (n:ℤ)+r a).card:ℝ)):ℝ):ℂ)*I)
      = ∏ p ∈ P, (1+∑ a ∈ S, γ a * (if (p:ℤ) ∣ (n:ℤ)+r a then (1:ℂ) else 0)) := by
    have hsum : (∑ a ∈ S, t a *
        ((P.filter fun (p : ℕ) => (p:ℤ) ∣ (n:ℤ)+r a).card:ℝ)) = ∑ p ∈ P, v p n := by
      rw [show (∑ p ∈ P, v p n) = ∑ a ∈ S, ∑ p ∈ P, t a *
        (if (p:ℤ) ∣ (n:ℤ)+r a then (1:ℝ) else 0) from sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [← mul_sum]
      congr 1
      simp
    rw [hsum, mul_sum]
    push_cast
    rw [sum_mul,Complex.exp_sum]
    apply prod_congr rfl
    intro p h
    simpa only [ofReal_mul, ofReal_ofNat] using localEq p h n
  obtain ⟨M,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hh := FiniteSieve.compare N S r γ P M hc hu model
  rw [sum_congr rfl (fun n (_ : n ∈ N) => ex n)]
  apply hh.trans
  let m := ∑ p ∈ P, (1:ℝ)/p
  have hm : 0 ≤ m := sum_nonneg fun _ _ => by positivity
  let k := M+1
  have hs' := esymm_le (fun p : ℕ => (1:ℝ)/p) P (fun _ _ => by positivity) k
  have htail : G^k * (∑ D ∈ P.powersetCard k, ∏ p ∈ D, (1:ℝ)/p) ≤ (C*m)^k/k.factorial := by
    rw [mul_pow, le_div_iff₀ (by positivity : 0 < (k.factorial:ℝ))]
    calc
      _ = G^k * ((k.factorial:ℝ) * ∑ D ∈ P.powersetCard k, ∏ p ∈ D, (1:ℝ)/p) := by ring
      _ ≤ G^k*m^k := mul_le_mul_of_nonneg_left hs' (pow_nonneg hG0 _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hG0 hG k) (pow_nonneg hm _)
  have hpoly : ∑ j ∈ range (k+1), (P.card.choose j : ℝ)*G^j ≤ ((1+C)*(1+(P.card:ℝ)))^k := calc
    _ ≤ ∑ j ∈ range (k+1), ((P.card:ℝ)*C)^j := by
      apply sum_le_sum
      intro j _
      rw [mul_pow]
      exact mul_le_mul (by exact_mod_cast Nat.choose_le_pow P.card j)
        (pow_le_pow_left₀ hG0 hG j) (pow_nonneg hG0 _) (by positivity)
    _ ≤ _ := (polynomial _ (by positivity) k).trans (pow_le_pow_left₀ (by positivity) (by nlinarith) k)
  change 2*(N.card:ℝ)*(G^k * _) + _ ≤ (N.card:ℝ)*(2*(C*m)^k/k.factorial) + 2*((1+C)*(1+(P.card:ℝ)))^k
  have hf : 2*(C*m)^k/(k.factorial:ℝ) = 2*((C*m)^k/(k.factorial:ℝ)) := by ring
  rw [hf]
  have hh' := mul_le_mul_of_nonneg_left htail (show 0 ≤ 2*(N.card:ℝ) by positivity)
  nlinarith [pow_nonneg (show 0 ≤ (1+C)*(1+(P.card:ℝ)) by positivity) k]



/-! The Mertens estimate comes from @senamakel (commit d757b84), via @marcusbuffett (PR 3727). The cutoff argument uses Stirling and an explicit order proportional to log log x. -/
section

open scoped Classical

namespace OMALib.Mertens

open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    log (N.factorial : ℝ) =
      ∑ p ∈ primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * log p := by
  rw [log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : log (N.factorial : ℝ) ≤ N * log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← log_pow]
  apply log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * log N - N ≤ log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := log_le_log (by positivity) h
  rw [log_exp, log_div hNp.ne' hf.ne', log_pow] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ primesLE N, log p / p ≤ log N + log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, sum_empty, Nat.cast_zero, log_zero, zero_add]
    exact log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ primesLE N, log p * ((N : ℝ) / p - 1) ≤ log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ primesLE N, log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ primesLE N, log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ primesLE N, log p / p ≤ N * (log N + log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, log n / ((n : ℝ) * ((n : ℝ) - 1))

theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    log N - 1 - primePowerConst ≤ ∑ p ∈ primesLE N, log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : log (N.factorial : ℝ) ≤
      ∑ p ∈ primesLE N, log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ primesLE N, log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ primesLE N, log p / p +
        ∑ p ∈ primesLE N, log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (log N - 1 - primePowerConst) ≤ N * ∑ p ∈ primesLE N, log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def mertens1Const : ℝ := log 4 + 1 + primePowerConst

theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ primesLE N, log p / p - log N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ primesLE (N + 1), f p =
      (∑ p ∈ primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ primesLE (N + 1), log p / p) - ∑ p ∈ primesLE N, log p / p) /
        log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < log ((N + 1 : ℕ) : ℝ) :=
      log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (log b - log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : log b - log a = log (b / a) := (log_div hb.ne' ha.ne').symm
  have hup := log_le_sub_one_of_pos hq
  have hlo := one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ primesLE N, (1 : ℝ) / p) - log (log N) -
    ((∑ p ∈ primesLE N, log p / p) - log N) / log N

theorem mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / log N - 1 / log ((N + 1 : ℕ) : ℝ)) := by
  set a := log N with ha_def
  set b := log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := log_pos (by linarith)
  have hab : a ≤ b := log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = log (((N + 1 : ℕ) : ℝ) / N) :=
      (log_div (by positivity) (by positivity)).symm
    have h2 := log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ primesLE N, log p / p
  set S1 := ∑ p ∈ primesLE (N + 1), log p / p
  set F0 := ∑ p ∈ primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (log b - log a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (log b - log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (log b - log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (log b - log a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring


end OMALib.Mertens
end

section
open Filter Finset Real Asymptotics
open scoped Topology BigOperators
open OMALib.Mertens
namespace Mass377
lemma Cpos : 0 ≤ mertens1Const := by
  exact (abs_nonneg _).trans (abs_sum_log_div_sub_log_le_nat 2)
lemma Gdiff (m n : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) :
    |mertensG n - mertensG m| ≤ (mertens1Const+1)*(1/log m-1/log n) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    calc |mertensG (n+1)-mertensG m| =
        |(mertensG (n+1)-mertensG n)+(mertensG n-mertensG m)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add (mertensG_step n (hm.trans hn)) ih
      _ = _ := by ring
lemma logTop : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
lemma natMertens : ∃ b : ℝ, Tendsto (fun n : ℕ => (∑ p ∈ primesLE n, (1:ℝ)/p) -
    log (log n)) atTop (𝓝 b) := by
  have hC : CauchySeq mertensG := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => (mertens1Const+1)/log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop logTop
    obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop 2).and (hlim.eventually_lt_const hε)).exists
    refine ⟨m,fun n hn => ?_⟩
    rw [dist_eq]
    apply (Gdiff m n hm hn).trans_lt
    have hn' : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have hp : 0≤(mertens1Const+1)*(1/log n) := mul_nonneg (by linarith [Cpos]) (by positivity [log_pos hn'])
    rw [mul_sub,←div_eq_mul_one_div]
    linarith
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hC
  let R (n : ℕ) := ((∑ p ∈ primesLE n, log p / p)-log n)/log n
  have hR : Tendsto R atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
      (show Tendsto (fun n : ℕ => mertens1Const/log n) atTop (𝓝 0) from tendsto_const_nhds.div_atTop logTop)
    filter_upwards [logTop.eventually_gt_atTop 0] with n hn
    dsimp only [R]
    rw [norm_eq_abs, abs_div,abs_of_pos hn]
    exact div_le_div_of_nonneg_right (abs_sum_log_div_sub_log_le_nat n) hn.le
  refine ⟨b,?_⟩
  simpa [R,mertensG] using hb.add hR
end Mass377
end

open Filter Real Finset

private lemma truncation_term (k : ℕ) (v : ℝ) (hv : 0 ≤ v) (hk : 6 ≤ k)
    (hlarge : 2*v*exp 1 ≤ k) : 2*v^k / k.factorial < 1/16 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hroot : 1 ≤ sqrt (2 * π * k) := by
    apply (le_sqrt (by norm_num) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left hk' (by positivity : 0 ≤ 2*π), pi_gt_three]
  have hv' : 2*v ≤ k/exp 1 := (le_div_iff₀ (exp_pos _)).2 hlarge
  have hf : (2*v)^k ≤ (k.factorial : ℝ) := calc
    _ ≤ ((k:ℝ)/exp 1)^k := pow_le_pow_left₀ (by positivity) hv' k
    _ ≤ sqrt (2 * π * k) * ((k:ℝ)/exp 1)^k := le_mul_of_one_le_left (by positivity) hroot
    _ ≤ _ := Stirling.le_factorial_stirling k
  rw [mul_pow] at hf
  have hp : (64 : ℝ) ≤ 2^k := by
    calc (64 : ℝ) = 2^(6:ℕ) := by norm_num
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk
  have h₆₄ := mul_le_mul_of_nonneg_right hp (pow_nonneg hv k)
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < k.factorial)]
  have hpos : (0:ℝ) < k.factorial := by positivity
  linarith

private theorem h3 : OMA.R_Erdos69_erdos_69_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro C hC
  let D := 4*exp 1*C
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨b,hM⟩ := Mass377.natMertens
  let y (n : ℕ) := log (log n)
  have hyTop : Tendsto y atTop atTop := tendsto_log_atTop.comp Mass377.logTop
  have hzTop := (tendsto_exp_div_pow_atTop 2).comp hyTop
  filter_upwards [hyTop.eventually_ge_atTop (max (max 1 (b+1)) (8*(D+7))),
    hzTop.eventually_ge_atTop (log (2*(1+C))), Mass377.logTop.eventually_gt_atTop (4*log 256),
    hM.eventually_lt_const (show b < b+1 by linarith), eventually_ge_atTop 2] with x hy hz hx hm hx2
  intro P hp
  have hy1 := (le_max_left (1:ℝ) (b+1)).trans ((le_max_left _ _).trans hy)
  have hyb := (le_max_right (1:ℝ) (b+1)).trans ((le_max_left _ _).trans hy)
  have hyd := (le_max_right _ _).trans hy
  have hx' : (1:ℝ)<x := by exact_mod_cast (show 1<x by omega)
  have hx0 : 0 < (x : ℝ) := by positivity
  have hlog := log_pos hx'
  let z := log x / (y x)^2
  change log (2*(1+C)) ≤ exp (log (log x)) / (y x)^2 at hz
  rw [exp_log hlog] at hz
  have hz' : 2*(1+C) ≤ exp z := (log_le_iff_le_exp (by positivity)).mp hz
  have hscale : (x:ℝ)^(1/(log (log x))^2 : ℝ) = exp z := by
    rw [rpow_def_of_pos hx0]
    congr 1
    dsimp [z,y]
    ring
  have hz1 : 1 ≤ exp z := by linarith
  have hpow : 1/(y x)^2 ≤ 1 := (div_le_one (by positivity [show 0 < y x by linarith])).2
    (by nlinarith [sq_nonneg (y x - 1)])
  have hP : P ⊆ primesLE x := by
    intro p h
    apply Nat.mem_primesLE.mpr
    refine ⟨?_,(hp p h).1⟩
    have hh := (hp p h).2
    have he := rpow_le_rpow_of_exponent_le hx'.le hpow
    rw [rpow_one] at he
    exact_mod_cast hh.trans he
  let m := ∑ p ∈ P, (1:ℝ)/p
  have hm0 : 0 ≤ m := by dsimp [m]; positivity
  have hm' : m ≤ 2*y x := by
    have hsub : m ≤ ∑ p ∈ primesLE x, (1:ℝ)/p :=
      sum_le_sum_of_subset_of_nonneg hP (by intros; positivity)
    change (∑ p ∈ primesLE x, (1:ℝ)/p) - y x < b+1 at hm
    linarith
  let k := ⌈D*y x⌉₊ + 6
  have hK : (k:ℝ) = (⌈D*y x⌉₊ : ℝ) + 6 := by simp [k]
  have h1 : D*y x ≤ (k:ℝ) := by linarith [Nat.le_ceil (D*y x)]
  have h2 : (k:ℝ) ≤ (D+7)*y x := by
    have := Nat.ceil_lt_add_one (show 0 ≤ D*y x by positivity [show 0 ≤ y x by linarith])
    linarith
  have hk8 : 8*(k:ℝ) ≤ (y x)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hyd (show 0 ≤ y x by linarith)]
  refine ⟨k, by dsimp [k]; omega, truncation_term k (C*m) (by positivity)
    (by dsimp [k]; omega) ?_, ?_⟩
  · calc
      2*(C*m)*exp 1 ≤ 2*(C*(2*y x))*exp 1 := by gcongr
      _ = D*y x := by dsimp [D]; ring
      _ ≤ _ := h1
  · have hsub : P ⊆ Icc 1 ⌊exp z⌋₊ := by
      intro p hp'
      refine mem_Icc.mpr ⟨(hp p hp').1.one_le, Nat.le_floor ?_⟩
      simpa only [hscale] using (hp p hp').2
    have hcard : (P.card:ℝ) ≤ exp z := by
      have hk' := card_le_card hsub
      simp only [Nat.card_Icc, Nat.add_sub_cancel] at hk'
      exact (Nat.cast_le.mpr hk').trans (Nat.floor_le (exp_pos _).le)
    have hb : (1+C)*(1+(P.card:ℝ)) ≤ exp z * exp z := by
      have := mul_le_mul_of_nonneg_right hz' (exp_pos z).le
      nlinarith [mul_le_mul_of_nonneg_left hcard (by linarith : 0 ≤ 1+C),
        mul_le_mul_of_nonneg_left hz1 (by linarith : 0 ≤ 1+C)]
    have hlogk : (z+z)*(k:ℝ) ≤ log x/4 := by
      dsimp [z]
      have hy2 : 0 < (y x)^2 := by positivity [show 0 < y x by linarith]
      field_simp [hy2.ne']
      nlinarith [mul_le_mul_of_nonneg_left hk8 hlog.le]
    have hsum : ((1+C)*(1+(P.card:ℝ)))^k ≤ exp (log x/4) := calc
      _ ≤ (exp z * exp z)^k := pow_le_pow_left₀ (by positivity) hb k
      _ = exp ((z+z)*(k:ℝ)) := by rw [← exp_add, mul_comm, exp_nat_mul]
      _ ≤ _ := exp_le_exp.mpr hlogk
    have h256 : 256 < exp (log x/4) := (log_lt_iff_lt_exp (by norm_num)).mp (by linarith)
    have heq : sqrt (x:ℝ) = exp (log x/4)*exp (log x/4) := by
      rw [sqrt_eq_rpow, rpow_def_of_pos hx0, ← exp_add]
      congr 1
      ring
    rw [heq]
    nlinarith [mul_lt_mul_of_pos_right h256 (exp_pos (log x/4))]

theorem OMA.solution : OMA.R_Erdos69_erdos_69_R1_H1_R1_H2_R1.H1 := OMA.R_Erdos69_erdos_69_R1_H1_R1_H2_R1_H1_R1.main h1 h2 h3
