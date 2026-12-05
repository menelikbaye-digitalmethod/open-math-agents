import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1

/-!
# Removing primes below a power threshold from the cofactor carry test

H1 is the simultaneous large-prime density problem. For each fixed exponent
cutoff D it tests only divisors p with p^D > MT. Its density constant must work
for all D and M. H2 concerns only a sum of explicit weights over individual
primes. The passage from these estimates to the original exception budget,
including the loss from the incomplete last digit block, is proved below.

Here is an analytic argument for H2. Write N = floor(X/p), d = floor(log_p N).
When N ≥ 1, p^d ≤ N, so weight(X,p)/X ≤ (2/p) ((p+1)/(2p))^d for odd p,
with the ratio 1/2 in place of (p+1)/(2p) for p=2. These ratios are at most
2/3. Fix D=2^s and group the primes p^D ≤ X in bands
X^(1/2^(m+1)) < p ≤ X^(1/2^m), m ≥ s. Then d ≥ 2^m-1.
Mertens' prime reciprocal estimate gives an absolute bound on the reciprocal
mass of each band (y,y²], including bounded y. Thus the normalized sum is
bounded by a constant times the tail sum of (2/3)^(2^m-1) over m ≥ s.
This tends to zero. The analytic argument is not formalized in this file.
-/

-- Reduction Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R1.H2.R4 of step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R1.H2
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R4

open Finset
open scoped Classical

private lemma quiet_tail {p q : ℕ}
    (h : ∀ j : ℕ, 1 ≤ j → 2 * (q % p^j) < p^j) :
    ∀ j : ℕ, 1 ≤ j → 2 * ((q/p) % p^j) < p^j := by
  intro j hj
  have hh := h (j+1) (by omega)
  rw [pow_succ', Nat.mod_mul] at hh
  by_contra! hn
  have he := Nat.mul_le_mul_left p hn
  nlinarith only [hh, he, Nat.zero_le (q%p)]

/-- Each full base-p digit removed leaves at most ceil(p/2) choices. -/
lemma box_bound (p d N : ℕ) :
    let Quiet := fun p q : ℕ => ∀ j : ℕ, 1 ≤ j → 2*(q % p^j) < p^j
    let digitBox := fun p N : ℕ => (range (N+1)).filter (Quiet p)
    (digitBox p N).card ≤ (N / p^d + 1) * ((p+1)/2)^d := by
  classical
  intro Quiet digitBox
  induction d generalizing N with
  | zero =>
    simpa [digitBox] using (card_filter_le (s := range (N+1)) (p := Quiet p))
  | succ d ih =>
    have hi : (digitBox p N).card ≤ ((digitBox p (N/p)) ×ˢ range ((p+1)/2)).card := by
      apply card_le_card_of_injOn (fun q : ℕ => (q/p, q%p))
      · intro q hq
        obtain ⟨hle, h⟩ := mem_filter.mp hq
        have hqN : q ≤ N := by have := mem_range.mp hle; omega
        have hu := Nat.div_le_div_right (c := p) hqN
        have hd := h 1 (by decide)
        simp only [pow_one] at hd
        change (q/p, q%p) ∈ _
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega), quiet_tail h⟩,
          mem_range.mpr (by dsimp; omega)⟩
      · intro a _ b _ hab
        have hdiv : a/p = b/p := congrArg Prod.fst hab
        have hmod : a%p = b%p := congrArg Prod.snd hab
        have he := Nat.mod_add_div a p
        rw [hmod,hdiv] at he
        exact he.symm.trans (Nat.mod_add_div b p)
    rw [card_product,card_range] at hi
    refine hi.trans ((Nat.mul_le_mul_right _ (ih (N/p))).trans_eq ?_)
    rw [Nat.div_div_eq_div_mul, pow_succ' p d, pow_succ, Nat.mul_assoc]

private lemma bad_bound {k M T i p : ℕ} (hk : k+1 < M) (hi : i ≤ k) :
    let y := fun t : ℕ => M*(t+1)-1-i
    let quiet := fun q : ℕ => ∀ j : ℕ, 1 ≤ j → 2*(q % p^j) < p^j
    let d := Nat.log p (M*T/p)
    ((range T).filter (fun t => p ∣ y t ∧ quiet (y t / p))).card ≤
      (M*T/p/p^d+1)*((p+1)/2)^d := by
  intro y quiet d
  have hM : 0 < M := by omega
  have hi0 (t : ℕ) : i+1 ≤ M*(t+1) :=
    calc
      i+1 ≤ M := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  refine le_trans (b := ((range (M*T/p+1)).filter quiet).card) ?_ (box_bound p _ _)
  apply card_le_card_of_injOn (fun t : ℕ => y t / p)
  · intro t ht
    obtain ⟨ht,hdiv,hquiet⟩ := mem_filter.mp ht
    have hu := Nat.mul_le_mul_left M (Nat.succ_le_of_lt (mem_range.mp ht))
    change M*(t+1) ≤ M*T at hu
    have hs : y t ≤ M*T := by dsimp [y]; omega
    have hq := Nat.div_le_div_right (c := p) hs
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),hquiet⟩
  · intro t ht u hu heq
    have ht' := Nat.div_mul_cancel (mem_filter.mp ht).2.1
    have hu' := Nat.div_mul_cancel (mem_filter.mp hu).2.1
    change y t / p = y u / p at heq
    rw [heq,hu'] at ht'
    change y u = y t at ht'
    dsimp [y] at ht'
    have a := hi0 t
    have b := hi0 u
    have he : M*(t+1) = M*(u+1) := by omega
    exact Nat.succ.inj ((Nat.mul_left_cancel hM he))

/-- Positive upper density after testing only primes above the fixed power
threshold X^(1/D). The density bound is uniform in M and D. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, k+1 < M → ∀ D A : ℕ, ∃ T ≥ A,
    ∃ G : Finset ℕ, G ⊆ range T ∧ T ≤ C*G.card ∧
      ∀ t ∈ G, ∀ i ≤ k, ∀ p : ℕ, p.Prime → M*T < p^D → p ∣ M*(t+1)-1-i →
        ∃ j : ℕ, 1 ≤ j ∧ p^j ≤ 2*((M*(t+1)-1-i)/p % p^j)

/-- A one-variable prime sum: its normalized mass tends uniformly to zero
as the exponent 1/D tends down to zero. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ D A : ℕ, ∀ X ≥ A, K * (∑ p ∈ (range (X+1)).filter (fun p => p.Prime ∧ p^D ≤ X),
      let d := Nat.log p (X/p)
      (X/p/p^d+1)*((p+1)/2)^d) ≤ X

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂
  classical
  intro k
  obtain ⟨C,hC,hdense⟩ := h₁ k
  let r := k+1
  let B := 8*C*r
  have hr : 0 < r := by dsimp [r]; omega
  have hB : 2 ≤ B := by dsimp [B]; nlinarith [Nat.le_mul_of_pos_left r hC]
  have hkB : k < B := by dsimp [B,r]; nlinarith [Nat.le_mul_of_pos_left (k+1) hC]
  refine ⟨B,hB,hkB,?_⟩
  intro M hM _
  have hmpos : 0 < M := by omega
  obtain ⟨D,A,hweight⟩ := h₂ (2*C*r*M)
  obtain ⟨T,hT,G,hsub,hd,hgood⟩ := hdense M hM D (A+M*B^2+B+1)
  have hTA : A ≤ M*T := by have := Nat.le_mul_of_pos_left T hmpos; omega
  let shift := fun M i t : ℕ => M*(t+1)-1-i
  let bad := fun M T i p : ℕ => (range T).filter (fun t => p ∣ shift M i t ∧
    ∀ j : ℕ, 1 ≤ j → 2*((shift M i t/p) % p^j) < p^j)
  let weight := fun X p : ℕ =>
    let d := Nat.log p (X/p)
    (X/p/p^d+1)*((p+1)/2)^d
  let P := (range (M*T+1)).filter (fun p => p.Prime ∧ p^D ≤ M*T)
  let U := (range r).biUnion (fun i => P.biUnion (fun p => bad M T i p))
  let S := ∑ p ∈ P, weight (M*T) p
  have hbadi (i : ℕ) (hi : i ∈ range r) :
      (P.biUnion (fun p => bad M T i p)).card ≤ S := by
    refine card_biUnion_le.trans (sum_le_sum ?_)
    intro p _
    exact bad_bound hM (by have := mem_range.mp hi; dsimp [r] at this; omega)
  have hU : U.card ≤ r*S :=
    calc
      U.card ≤ _ := card_biUnion_le
      _ ≤ ∑ _i ∈ range r, S := sum_le_sum hbadi
      _ = _ := by simp
  have hw : (2*C*r*M)*S ≤ M*T := hweight _ hTA
  have herr : (2*C)*U.card ≤ T := by
    refine Nat.le_of_mul_le_mul_left ?_ hmpos
    calc
      M*((2*C)*U.card) ≤ M*((2*C)*(r*S)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hU)
      _ = (2*C*r*M)*S := by ring
      _ ≤ M*T := hw
  let F := G \ U
  have hF : F ⊆ range T := (sdiff_subset).trans hsub
  have hsplit := card_sdiff_add_card_inter G U
  have hint : (G ∩ U).card ≤ U.card := card_le_card inter_subset_right
  have hsurv : T ≤ 2*C*F.card := by
    have hG : G.card ≤ F.card + U.card := by dsimp [F]; omega
    have hx := Nat.mul_le_mul_left (2*C) hG
    nlinarith only [hd,herr,hx]
  have hs : B * Nat.sqrt (M*T) ≤ T := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      (B * Nat.sqrt (M*T))^2 ≤ B^2 * (M*T) := by
        rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
      _ = (M*B^2)*T := by ring
      _ ≤ T^2 := by rw [show T^2 = T*T by ring]; exact Nat.mul_le_mul_right _ (by omega)
  have hdiv := Nat.div_mul_le_self T B
  have hcost : B*(T/B+Nat.sqrt (M*T)+1) < 4*T := by
    nlinarith only [hT, hdiv, hs, Nat.zero_le A, Nat.zero_le (M*B^2)]
  have hbudget : r*(T/B+Nat.sqrt (M*T)+1) < F.card := by
    by_contra! h
    have h' := hsurv.trans (Nat.mul_le_mul_left (2*C) h)
    change (8*C*r)*(T/B+Nat.sqrt (M*T)+1) < 4*T at hcost
    nlinarith only [h',hcost]
  refine ⟨T, range T \ F,sdiff_subset,?_,?_⟩
  · have hc := card_sdiff_add_card_eq_card hF
    rw [card_range] at hc
    change _ + r*_ < T
    omega
  · intro t ht he p hp _ i hi hdivp
    have htR := mem_range.mpr ht
    have htF : t ∈ F := by
      by_contra ha
      exact he (mem_sdiff.mpr ⟨htR,ha⟩)
    obtain ⟨htG,htU⟩ := mem_sdiff.mp htF
    right
    by_cases hl : M*T < p^D
    · exact hgood t htG i hi p hp hl hdivp
    · by_contra! hq
      apply htU
      have hit : i ∈ range r := mem_range.mpr (by dsimp [r]; omega)
      have hy : 0 < shift M i t := by
        have hu := Nat.le_mul_of_pos_right M (by omega : 0 < t+1)
        dsimp [shift]
        omega
      have hyT : shift M i t ≤ M*T := by
        have ha : M*(t+1) ≤ M*T := Nat.mul_le_mul_left _ (by omega)
        dsimp [shift]
        omega
      have hpX := (Nat.le_of_dvd hy hdivp).trans hyT
      have hpP : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega),hp,by omega⟩
      exact mem_biUnion.mpr ⟨i,hit,mem_biUnion.mpr ⟨p,hpP,
        mem_filter.mpr ⟨htR,hdivp,hq⟩⟩⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R4
