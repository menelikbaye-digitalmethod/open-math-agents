import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2
import Mathlib

/-!
# Simultaneous smooth windows and interior digit tests

The square-root obstruction was identified in the ancestor discussion by
@ronortizacosta (#216554) and @ChristFollower873461 (#223874). The distinction
between simultaneous smoothness and medium-prime carries also appears in
@596050's heuristic (#242385). @CataP97 (#246181) bounded failures in the
low range p^d ≤ T using progression residue classes and dyadic summation.

Here the exponent interval removed is adjacent to the square-root boundary.
For each dyadic shell the shifted progression occupies one residue class per
offset and prime. Chebyshev's estimate bounds the total fraction removed by
64(k+1)/C, uniformly in the fixed progression modulus. This lets the two
density hypotheses use an arbitrary fixed positive exponent gap.
-/
namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2

open Finset Filter

private theorem dyadic_chebyshev :
    ∃ H : ℕ, ∀ b ≥ H, (b+1)*(2^(b+1)).primeCounting ≤ 8*2^b := by
  have cheb : ∀ᶠ L : ℕ in atTop,
      (L.primeCounting:ℝ) ≤ (Real.log 4+1)*L/Real.log L := by
    filter_upwards [(tendsto_natCast_atTop_atTop.eventually
      (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num)))] with L h
    simpa using h
  obtain ⟨H,hH⟩ := eventually_atTop.mp cheb
  refine ⟨H,?_⟩
  intro b hb
  have hbig : H ≤ 2^(b+1) := by have := Nat.lt_two_pow_self (n:=b+1); omega
  have hbpos : (0:ℝ) < Real.log ((2:ℝ)^(b+1)) := Real.log_pos (one_lt_pow₀ (by norm_num) (by omega))
  have h := hH (2^(b+1)) hbig
  push_cast at h
  have bound := (le_div_iff₀ hbpos).mp h
  rw [Real.log_pow] at bound
  have hlog : Real.log 4 + 1 ≤ 4*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_gt_d9]
  have hlast := mul_le_mul_of_nonneg_right hlog (show (0:ℝ) ≤ 2^(b+1) by positivity)
  push_cast at bound
  rw [show (2:ℝ)^(b+1)=2^b*2 by ring] at hlast bound
  exact_mod_cast (show ((b:ℝ)+1)*(Nat.primeCounting (2^(b+1)):ℝ) ≤ 8*(2:ℝ)^b from
    le_of_mul_le_mul_right (a:=Real.log 2) (by linarith only [bound, hlast]) (Real.log_pos (by norm_num : (1:ℝ) < 2)))

private theorem one_band {M k s b T : ℕ} (hM : 0 < M) (hMsmall : M < 2^b) (hT : T ≤ 2^s) (hb : b ≤ s)
    (hc : (b+1)*(2^(b+1)).primeCounting ≤ 8*2^b)
    {E : Finset ℕ} (hE : E ⊆ range T) (hw : ∀ t ∈ E, (∃ i ≤ k, ∃ p h : ℕ, p.Prime ∧ M*(t+1)=p*h+i+1 ∧ 2^b ≤ p ∧ p < 2^(b+1))) :
    (b+1)*E.card ≤ 16*(k+1)*2^s := by
  let P := Nat.primesLE (2^(b+1))
  let box := (range (k+1) ×ˢ P) ×ˢ range (2^(s-b)+1)
  classical
  let sol (i p t : ℕ) := M*(t+1) ≡ i+1 [MOD p]
  let residue (i p : ℕ) := if hv : ∃ t, sol i p t then (Classical.choose hv)%p else 0
  let decode (e : (ℕ × ℕ) × ℕ) := residue e.1.1 e.1.2 + e.1.2*e.2
  have prod : (2:ℕ)^b*2^(s-b)=2^s := by rw [← pow_add]; congr 1; omega
  have cover : E ⊆ box.image decode := by
    intro t ht
    obtain ⟨i,hi,p,h,hp,heq,hlo,hhi⟩ := hw t ht
    have htT := mem_range.mp (hE ht)
    have hsol : sol i p t := by
      change M*(t+1) ≡ i+1 [MOD p]
      calc M*(t+1) = p*h+(i+1) := by omega
           _ ≡ 0+(i+1) [MOD p] := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p h)).add_right _
           _ = _ := by simp
    have hv : ∃ z, sol i p z := ⟨t,hsol⟩
    have hc : p.Coprime M := hp.coprime_iff_not_dvd.mpr (fun hd =>
      (hMsmall.trans_le hlo).not_ge (Nat.le_of_dvd hM hd))
    have hm : Classical.choose hv ≡ t [MOD p] := by
      apply Nat.ModEq.add_right_cancel' 1
      apply Nat.ModEq.cancel_left_of_coprime hc
      exact (show M*(Classical.choose hv+1) ≡ i+1 [MOD p] from Classical.choose_spec hv).trans
        (show M*(t+1) ≡ i+1 [MOD p] from hsol).symm
    have hlim : t/p ≤ 2^(s-b) := by
      apply Nat.le_of_mul_le_mul_left (c:=2^b) _ (by positivity)
      calc 2^b*(t/p) ≤ p*(t/p) := by gcongr
           _ ≤ t := Nat.mul_div_le t p
           _ ≤ _ := htT.le.trans (hT.trans_eq prod.symm)
    refine mem_image.mpr ⟨((i,p),t/p),mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr
      (show i < k+1 by omega),Nat.mem_primesLE.mpr ⟨hhi.le,hp⟩⟩, mem_range.mpr (by omega)⟩,?_⟩
    change residue i p + p*(t/p)=t
    rw [show residue i p = t%p by simpa [residue,hv,Nat.ModEq] using hm]
    exact Nat.mod_add_div _ _
  have hcard : E.card ≤ (k+1)*(2^(b+1)).primeCounting*(2^(s-b)+1) := calc
    _ ≤ (box.image decode).card := card_le_card cover
    _ ≤ box.card := card_image_le
    _ = _ := by simp [box,P,Nat.primesLE_card_eq_primeCounting]
  have hlen : 2^(s-b)+1 ≤ 2*2^(s-b) := by
    have : 0 < (2:ℕ)^(s-b) := by positivity
    omega
  calc (b+1)*E.card ≤ (b+1)*((k+1)*(2^(b+1)).primeCounting*(2^(s-b)+1)) := by gcongr
       _ = (k+1)*((b+1)*(2^(b+1)).primeCounting)*(2^(s-b)+1) := by ring
       _ ≤ (k+1)*(8*2^b)*(2*2^(s-b)) := by gcongr
       _ = 16*(k+1)*2^s := by rw [←prod]; ring

/-- Uniform upper bound for every band of consecutive exponents above a
single absolute threshold. No assumptions on the cofactors are necessary. -/
theorem band_bound :
    ∃ H : ℕ, ∀ M k s a b T : ℕ, 0 < M → M < 2^a → H ≤ a → b ≤ s → T ≤ 2^s →
      ∀ E : Finset ℕ, E ⊆ range T → (∀ t ∈ E, (∃ i ≤ k, ∃ p h : ℕ, p.Prime ∧ M*(t+1)=p*h+i+1 ∧ 2^a ≤ p ∧ p < 2^(b+1))) →
        (a+1)*E.card ≤ (b+1-a)*(16*(k+1)*2^s) := by
  classical
  obtain ⟨H,hH⟩ := dyadic_chebyshev
  refine ⟨H,?_⟩
  intro M k s a b T hM hMsmall ha hb hT E hE hw
  let shells (j:ℕ) := E.filter (fun t => (∃ i ≤ k, ∃ p h : ℕ, p.Prime ∧ M*(t+1)=p*h+i+1 ∧ 2^j ≤ p ∧ p < 2^(j+1)))
  have cover : E ⊆ (Icc a b).biUnion shells := by
    intro t ht
    obtain ⟨i,hi,p,h,hp,heq,hlo,hhi⟩ := hw t ht
    let j := Nat.log 2 p
    have hjlo : a ≤ j := Nat.le_log_of_pow_le (by decide) hlo
    have hjhi : j < b+1 := Nat.log_lt_of_lt_pow hp.ne_zero hhi
    exact mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hjlo,by omega⟩, mem_filter.mpr ⟨ht,i,hi,p,h,hp,
      heq,Nat.pow_log_le_self 2 hp.ne_zero,Nat.lt_pow_succ_log_self (by decide) p⟩⟩
  have small (j) (hj : j ∈ Icc a b) : (a+1)*(shells j).card ≤ 16*(k+1)*2^s := by
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hj
    apply (Nat.mul_le_mul_right _ (Nat.add_le_add_right hlo 1)).trans
    exact one_band hM (hMsmall.trans_le (Nat.pow_le_pow_right (by decide) hlo)) hT (hhi.trans hb) (hH j (ha.trans hlo))
      ((filter_subset _ _).trans hE) (fun _ ht => (mem_filter.mp ht).2)
  calc (a+1)*E.card ≤ (a+1)*((Icc a b).biUnion shells).card := Nat.mul_le_mul_left _ (card_le_card cover)
       _ ≤ (a+1)*(∑ j ∈ Icc a b, (shells j).card) := Nat.mul_le_mul_left _ card_biUnion_le
       _ = ∑ j ∈ Icc a b, (a+1)*(shells j).card := Finset.mul_sum ..
       _ ≤ ∑ _j ∈ Icc a b, 16*(k+1)*2^s := sum_le_sum small
       _ = _ := by simp [Nat.card_Icc]

/-- At T=4^m the exceptional set in a width-1/C fraction of the
upper half-exponent has density at most 64(k+1)/C, independent of M.
The constant M+2 in the upper endpoint accommodates every prime p
with p² ≤ 2 M T. -/
theorem calibrated (M k C : ℕ) (hM : 0 < M) (hC : 2 ≤ C) :
    ∃ H : ℕ, ∀ m ≥ H, ∀ E : Finset ℕ, E ⊆ range (4^m) →
      (∀ t ∈ E, (∃ i ≤ k, ∃ p h : ℕ, p.Prime ∧ M*(t+1)=p*h+i+1 ∧ 2^(m-m/C) ≤ p ∧ p < 2^((m+M+2)+1))) →
      C*E.card ≤ 64*(k+1)*4^m := by
  obtain ⟨H,hh⟩ := band_bound
  refine ⟨C*(M+H+3),?_⟩
  intro m hm E hE hw
  have hr := Nat.mul_div_le m C
  have hr2 := (Nat.mul_le_mul_right (m/C) hC).trans hr
  have hCH := Nat.mul_le_mul_right (M+H+3) hC
  have hu : H ≤ m-m/C := by omega
  have htop : m+M+2 ≤ 2*m := by omega
  have hMsmall : M < 2^(m-m/C) := (show M ≤ m-m/C by omega).trans_lt Nat.lt_two_pow_self
  have ht : (4:ℕ)^m=2^(2*m) := by rw [pow_mul]; norm_num
  have hbound := hh M k (2*m) (m-m/C) (m+M+2) (4^m) hM hMsmall hu htop ht.le E hE hw
  rw [←ht] at hbound
  have width : m+M+2+1-(m-m/C)=m/C+(M+3) := by omega
  rw [width] at hbound
  have hCM : C*(M+3) ≤ m :=
    (Nat.mul_le_mul_left C (show M+3 ≤ M+H+3 by omega)).trans hm
  have hwidth : C*(m/C+(M+3)) ≤ 2*m := by rw [Nat.mul_add]; omega
  have hden : 2*m ≤ 4*(m-m/C+1) := by omega
  apply Nat.le_of_mul_le_mul_left (c:=m-m/C+1) _ (by omega)
  calc (m-m/C+1)*(C*E.card) = C*((m-m/C+1)*E.card) := by ring
       _ ≤ C*((m/C+(M+3))*(16*(k+1)*4^m)) := Nat.mul_le_mul_left _ hbound
       _ = (C*(m/C+(M+3)))*(16*(k+1)*4^m) := by ring
       _ ≤ (4*(m-m/C+1))*(16*(k+1)*4^m) := Nat.mul_le_mul_right _ (hwidth.trans hden)
       _ = _ := by ring

/-- In square-root-smooth windows it suffices to check primes below the
inner endpoint. At most a 64(k+1)/C fraction of the parameter interval is lost. -/
theorem smooth_transfer (M k C : ℕ) (hM : k+1 < M) (hC : 2 ≤ C) :
    ∃ H : ℕ, ∀ m ≥ H, ∀ B : ℕ, ∀ A : Finset ℕ, A ⊆ range (4^m) →
      (∀ t ∈ A, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M*(t+1)-1-i → p^2 ≤ 2*(M*(t+1)-1)) →
      (∀ t ∈ A, ∀ p : ℕ, p.Prime → B < p → p < 2^(m-m/C) → ∀ i ≤ k,
        p ∣ M*(t+1)-1-i → ∃ r : ℕ, p ≤ 2*(((M*(t+1)-1)/p^r)%p)) →
      ∃ G ⊆ A, C*(A\G).card ≤ 64*(k+1)*4^m ∧ ∀ t ∈ G, ∀ p : ℕ,
        p.Prime → B < p → ∀ i ≤ k, p ∣ M*(t+1)-1-i →
        ∃ r : ℕ, p ≤ 2*(((M*(t+1)-1)/p^r)%p) := by
  classical
  obtain ⟨H,hh⟩ := calibrated M k C (by omega) hC
  refine ⟨H,?_⟩
  intro m hm B A hA hs hi
  let forbidden (t : ℕ) := (∃ i ≤ k, ∃ p h : ℕ, p.Prime ∧ M*(t+1)=p*h+i+1 ∧ 2^(m-m/C) ≤ p ∧ p < 2^((m+M+2)+1))
  let G := A.filter (fun t => ¬ forbidden t)
  have hG : G ⊆ A := filter_subset _ _
  refine ⟨G,hG,hh m hm _ (sdiff_subset.trans hA) ?_,?_⟩
  · intro t ht
    obtain ⟨ha,hg⟩ := mem_sdiff.mp ht
    by_contra denied
    exact hg (mem_filter.mpr ⟨ha,denied⟩)
  · intro t ht p hp hpB i hik hd
    apply hi t (hG ht) p hp hpB _ i hik hd
    by_contra! missed
    apply (mem_filter.mp ht).2
    have htT := mem_range.mp (hA (hG ht))
    have hsize := hs t (hG ht) p hp hpB i hik hd
    obtain ⟨q,hd⟩ := hd
    have hsmall : M ≤ M*(t+1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    refine ⟨i,hik,p,q,hp,by omega,missed,?_⟩
    have hMt := Nat.mul_le_mul_left M (show t+1 ≤ 4^m by omega)
    have hprod : p^2 ≤ (2*M)*4^m := by
      calc p^2 ≤ 2*(M*(t+1)-1) := hsize
           _ ≤ 2*(M*4^m) := by omega
           _ = _ := by ring
    have hlarge : 2*M < 2^(M+3) := by
      rw [pow_add]
      nlinarith only [Nat.lt_two_pow_self (n:=M)]
    have hscale : 2*M < (2^(M+3))^2 := hlarge.trans_le
      (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by positivity))
    have hupper := Nat.mul_lt_mul_of_pos_right hscale (show 0 < (4:ℕ)^m by positivity)
    have heq : (2^(M+3))^2 * 4^m = (2^(m+M+2+1))^2 := by
      rw [show m+M+2+1=m+(M+3) by omega, pow_add]
      rw [show (4:ℕ)^m=(2^m)^2 by rw [←pow_mul, Nat.mul_comm]; rw [pow_mul]; norm_num]
      ring
    rw [heq] at hupper
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (hprod.trans_lt hupper)

private theorem scale_budget (M k L D m : ℕ)
    (hm : 4*(D*L*(k+1))*(M+1) ≤ m) :
    2*(D*L)*((k+1)*(Nat.sqrt (M*4^m)+1)) < 4^m := by
  let Z := 2^m
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hpow : (4:ℕ)^m=Z*Z := by
    dsimp [Z]
    rw [←pow_add,←Nat.two_mul,pow_mul]
    norm_num
  have hs : Nat.sqrt (M*4^m) ≤ (M+1)*Z := by
    apply Nat.mul_self_le_mul_self_iff.mp
    calc _ ≤ M*4^m := Nat.sqrt_le _
         _ ≤ ((M+1)*(M+1))*4^m := Nat.mul_le_mul_right _ ((Nat.le_succ M).trans (Nat.le_mul_self _))
         _ = _ := by rw [hpow]; ring
  have hunit : Nat.sqrt (M*4^m)+1 ≤ 2*((M+1)*Z) := by
    have : 0 < (M+1)*Z := by positivity
    omega
  calc 2*(D*L)*((k+1)*(Nat.sqrt (M*4^m)+1)) ≤ 2*(D*L)*((k+1)*(2*((M+1)*Z))) := by gcongr
       _ = (4*(D*L*(k+1))*(M+1))*Z := by ring
       _ ≤ m*Z := Nat.mul_le_mul_right _ hm
       _ < Z*Z := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self hZ
       _ = _ := hpow.symm

/-- Simultaneous square-root smoothness has a positive density surplus
over any specified multiple of the sieve budget along arbitrarily large scales. -/
def H1 : Prop :=
  ∀ k L B₀ : ℕ, 0 < L → ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ B₀ ≤ B ∧
    ∀ M : ℕ, k+1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ D : ℕ, 0 < D ∧ ∀ H : ℕ, ∃ m ≥ H, ∃ A : Finset ℕ,
      A ⊆ range (4^m) ∧
      4^m+D*(L*((k+1)*(4^m/B))) ≤ D*A.card ∧
      ∀ t ∈ A, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M*(t+1)-1-i → p^2 ≤ 2*(M*(t+1)-1)

/-- A positive fraction of all the smooth windows pass the interior
digit tests, at every sufficiently large scale for each fixed exponent gap. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ L B₀ : ℕ, 0 < L ∧ ∀ B ≥ B₀, 2 ≤ B → k < B →
    ∀ M : ℕ, k+1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ C : ℕ, 2 ≤ C → ∃ H : ℕ, ∀ m ≥ H,
      let smooth (t : ℕ) := ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M*(t+1)-1-i → p^2 ≤ 2*(M*(t+1)-1)
      ∃ I : Finset ℕ, I ⊆ range (4^m) ∧ (∀ t ∈ I, smooth t) ∧
        (∀ t ∈ I, ∀ p : ℕ, p.Prime → B < p → p < 2^(m-m/C) → ∀ i ≤ k,
          p ∣ M*(t+1)-1-i → ∃ r : ℕ, p ≤ 2*(((M*(t+1)-1)/p^r)%p)) ∧
        ∀ A : Finset ℕ, A ⊆ range (4^m) → (∀ t ∈ A, smooth t) → A.card ≤ L*I.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2.H3 := by
  intro smooth interior _ _ k
  obtain ⟨L,B₀,hL,percent⟩ := interior k
  obtain ⟨B,hB,hk,hB₀,mass⟩ := smooth k L B₀ hL
  refine ⟨B,hB,hk,?_⟩
  intro M hM helig
  obtain ⟨D,hD,masses⟩ := mass M hM helig
  let C := 128*(k+1)*(D*L)
  have hC : 2 ≤ C := by
    have h := Nat.succ_le_of_lt (show 0 < (k+1)*(D*L) by positivity)
    dsimp [C]
    nlinarith only [h]
  obtain ⟨H₁,hinner⟩ := percent B hB₀ hB hk M hM helig C hC
  obtain ⟨H₂,hshell⟩ := smooth_transfer M k C hM hC
  obtain ⟨m,hm,A,hA,hAmass,hAsmooth⟩ := masses (max H₁ (max H₂ (4*(D*L*(k+1))*(M+1))))
  obtain ⟨I,hI,hIsmooth,hIinner,hratio⟩ := hinner m (by omega)
  obtain ⟨G,hG,hloss,hgood⟩ := hshell m (by omega) B I hI hIsmooth hIinner
  refine ⟨4^m,G,hG.trans hI,?_,hgood⟩
  let base := (k+1)*(4^m/B)
  let rest := (k+1)*(Nat.sqrt (M*4^m)+1)
  let W := D*L
  have hmass : 4^m+W*base ≤ W*I.card := by
    calc 4^m+W*base = 4^m+D*(L*base) := by dsimp [W]; ring
         _ ≤ D*A.card := hAmass
         _ ≤ D*(L*I.card) := Nat.mul_le_mul_left _ (hratio A hA hAsmooth)
         _ = _ := by dsimp [W]; ring
  have hrest : 2*(W*rest) < 4^m := by
    simpa [W,rest,mul_assoc] using scale_budget M k L D m (by omega)
  have hcost : 2*(W*(I\G).card) ≤ 4^m := by
    apply Nat.le_of_mul_le_mul_left (c:=64*(k+1)) _ (by positivity)
    calc (64*(k+1))*(2*(W*(I\G).card)) = C*(I\G).card := by dsimp [W,C]; ring
         _ ≤ _ := hloss
  have hsplit := card_sdiff_add_card_eq_card hG
  have hsplit' : W*(I\G).card + W*G.card = W*I.card := by rw [←Nat.mul_add,hsplit]
  have hstrict : W*(base+rest) < W*G.card := by rw [Nat.mul_add]; omega
  have result := Nat.lt_of_mul_lt_mul_left hstrict
  simpa only [base,rest,Nat.mul_add,Nat.mul_one,Nat.add_assoc] using result

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2
