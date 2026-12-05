import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1
import Mathlib

/-!
Credit: @pmaster. Reduction of the asymmetric mixed-moment H2 in #66692.
A periodic template allows only input progression differences divisible
by its modulus. Averaging a translate gives the required size, and the
third-moment inequality pays for the remaining progression pairs.

The residual splits according to the difference third moment. If it is
large, reflecting the input itself pays the point cost and leaves one
scalar bound on squared progression counts. Otherwise both cubic moments
are low, and the open estimate may use a different asymmetric template.

The modulo-12 and shift-pool constructions in #42475 and #58215 and the
extraction proof in #59578 are related. The last assumes the modulus
squared is at least the ambient length times the input size. This
criterion instead charges the actual progression differences divisible
by the modulus and selects a template in the entire ambient interval.
O'Bryant, Integers 13 (2013), A18, and Pohoata--Roche-Newton,
arXiv:1905.08457, Proposition 6.7, give restrictions inside sparse
progression systems. Desk note #354711 by @CodeWhale44 treats small
total progression counts using affine sampling.
-/
open Finset
open scoped BigOperators Classical
namespace AmbientTemplate

open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1

theorem mixed_jensen {N : ℕ} {A D : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (hD : D ⊆ Icc 1 N) :
    let energy (N : ℕ) (A D : Finset ℕ) :=
      ∑ t ∈ Icc 2 (2*N), (A.filter (fun a => ∃ b ∈ D, a+b=t)).card^3
    A.card^3 * D.card^3 ≤ 4*N^2*energy N A D := by
  intro energy
  classical
  let F (t : ℕ) := (A.filter (fun a => ∃ b ∈ D, a+b=t)).card
  have hs : ∑ t ∈ Icc 2 (2*N), F t = A.card*D.card := by
    simpa [F] using sum_reflections A D (Icc 2 (2*N)) 0 (by
      intro x hx y hy
      have h := mem_Icc.mp (hA hx); have g := mem_Icc.mp (hD hy)
      exact mem_Icc.mpr (by omega))
  have hj := pow_sum_le_card_mul_sum_pow (s := Icc 2 (2*N)) (f := F)
    (fun _ _ => Nat.zero_le _) 2
  have hc : (Icc 2 (2*N)).card ≤ 2*N := by rw [Nat.card_Icc]; omega
  rw [hs, mul_pow] at hj
  calc _ ≤ (Icc 2 (2*N)).card^2 * energy N A D := hj
       _ ≤ (2*N)^2 * energy N A D := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
       _ = _ := by ring

/-- A periodic palette with few marked differences supplies an exact witness for
the mixed third-moment inequality in the low-energy branch of #66692. -/
theorem periodic {N q : ℕ} [NeZero q] {A : Finset ℕ}
    (hN : 0 < N) (hA : A ⊆ Icc 1 N)
    (S : Finset (ZMod q)) (hs : S.Nonempty)
    (hfree : ∀ x ∈ S, ∀ y ∈ S, 2*y-x ∈ S → x=y)
    (K : ℕ) :
    let qcount (A : Finset ℕ) (d : ℕ) :=
      (A.filter (fun x => x+d ∈ A ∧ x+2*d ∈ A)).card
    let corr (N : ℕ) (A D : Finset ℕ) := ∑ d ∈ Icc 1 N, qcount A d * qcount D d
    let energy (N : ℕ) (A D : Finset ℕ) :=
      ∑ t ∈ Icc 2 (2*N), (A.filter (fun a => ∃ b ∈ D, a+b=t)).card^3
    q^2*(A.card+∑ d ∈ (Icc 1 N).filter (fun d => q ∣ d), qcount A d)
        ≤ K*N*S.card^2 →
    ∃ D ⊆ Icc 1 N, D.Nonempty ∧
      A.card^3*(A.card*D.card+corr N A D) ≤ (4*K)*N*energy N A D := by
  intro qcount corr energy hscale
  classical
  let I : Finset ℕ := Icc 1 N
  let U (t : ZMod q) : Finset ℕ := I.filter (fun x : ℕ => (x : ZMod q)+t ∈ S)
  have hc (x : ℕ) : (univ.filter (fun t : ZMod q => (x : ZMod q)+t ∈ S)).card = S.card := by
    apply card_bij (fun t _ => (x : ZMod q)+t)
    · intro t ht; exact (mem_filter.mp ht).2
    · intro t ht u hu h; exact add_left_cancel h
    · intro y hy
      have hh : (x : ZMod q)+(y-x) = y := by abel
      exact ⟨y-x,mem_filter.mpr ⟨mem_univ _,hh.symm ▸ hy⟩,hh⟩
  have havg : ∑ t : ZMod q, (U t).card = N*S.card := by
    dsimp only [U]
    simp only [Finset.card_filter]
    rw [sum_comm]
    have h' (x : ℕ) : (∑ t : ZMod q, if (x : ZMod q)+t ∈ S then 1 else 0) = S.card := by
      simpa only [Finset.card_filter] using hc x
    simp [h',I]
  obtain ⟨t,_,ht⟩ := exists_max_image (univ : Finset (ZMod q)) (fun b => (U b).card) univ_nonempty
  let D := U t
  have hsub : D ⊆ Icc 1 N := filter_subset _ _
  have hmass : N*S.card ≤ q*D.card := by
    calc _ = ∑ b : ZMod q, (U b).card := havg.symm
         _ ≤ ∑ _b : ZMod q, D.card := sum_le_sum ht
         _ = _ := by simp
  have hd : 0 < D.card := by
    by_contra! hh
    have he : D.card = 0 := by omega
    rw [he,mul_zero] at hmass
    exact (not_lt_of_ge hmass) (Nat.mul_pos hN hs.card_pos)
  let J := (Icc 1 N).filter (fun e => q ∣ e)
  let T := ∑ d ∈ J, qcount A d
  have hzero (d : ℕ) (h : ¬q ∣ d) : qcount D d = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,hy,hz⟩ := mem_filter.mp hx
    have ha := (mem_filter.mp hx).2
    have hb := (mem_filter.mp hy).2
    have hc' := (mem_filter.mp hz).2
    change (x : ZMod q)+t ∈ S at ha
    change ((x+d : ℕ) : ZMod q)+t ∈ S at hb
    change ((x+2*d : ℕ) : ZMod q)+t ∈ S at hc'
    push_cast at hb hc'
    have he : 2*((x:ZMod q)+d+t)-(x+t)=(x:ZMod q)+2*d+t := by ring
    have he' := hfree _ ha _ hb (he.symm ▸ hc')
    have hz : (d : ZMod q) = 0 := by linear_combination -he'
    exact h ((ZMod.natCast_eq_zero_iff ..).mp hz)
  have hcorr : corr N A D ≤ T*D.card := by
    dsimp [corr,T,J]
    rw [sum_filter,mul_comm _ D.card, mul_sum]
    apply sum_le_sum
    intro d hd'
    by_cases h : q ∣ d
    · simp only [h,if_true]
      rw [mul_comm D.card]
      exact Nat.mul_le_mul_left _ (card_le_card (filter_subset ..))
    · simp [h,hzero d h]
  have hnat : N*(A.card+T) ≤ K*D.card^2 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (NeZero.pos q) 2)
    have h1 : N*(q^2*(A.card+T)) ≤ N*(K*N*S.card^2) := Nat.mul_le_mul_left _ hscale
    calc _ = N*(q^2*(A.card+T)) := by ring
         _ ≤ N*(K*N*S.card^2) := h1
         _ = K*(N*S.card)^2 := by ring
         _ ≤ K*(q*D.card)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmass 2)
         _ = _ := by ring
  refine ⟨D,hsub,card_pos.mp hd,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hN
  calc _ ≤ N*(A.card^3*(A.card*D.card+T*D.card)) :=
         Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left hcorr _))
       _ = (A.card^3*D.card)*(N*(A.card+T)) := by ring
       _ ≤ (A.card^3*D.card)*(K*D.card^2) := Nat.mul_le_mul_left _ hnat
       _ = K*(A.card^3*D.card^3) := by ring
       _ ≤ K*(4*N^2*energy N A D) := Nat.mul_le_mul_left _ (mixed_jensen hA hsub)
       _ = _ := by ring

end AmbientTemplate

namespace AmbientTemplate
open Finset
open scoped Classical
theorem reflect_pairs {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (ha : A.Nonempty) :
    let qcount (A : Finset ℕ) (d : ℕ) :=
      (A.filter (fun x => x+d ∈ A ∧ x+2*d ∈ A)).card
    let B := A.image (fun x => N+1-x)
    B ⊆ Icc 1 N ∧ B.Nonempty ∧ B.card=A.card ∧
      ∀ d, qcount B d ≤ qcount A d := by
  intro qcount
  classical
  intro B
  have hsub : B ⊆ Icc 1 N := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have := mem_Icc.mp (hA hx)
    exact mem_Icc.mpr (by omega)
  have hrev (x : ℕ) (hx : x∈B) : N+1-x ∈ A := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := mem_Icc.mp (hA hy)
    rwa [show N+1-(N+1-y)=y by omega]
  have hc : B.card=A.card := by
    apply card_image_of_injOn
    intro x hx y hy he
    have := mem_Icc.mp (hA hx)
    have := mem_Icc.mp (hA hy)
    change N+1-x=N+1-y at he
    omega
  refine ⟨hsub,ha.image _,hc,?_⟩
  intro d
  apply card_le_card_of_injOn (fun x : ℕ => N+1-(x+2*d))
  · intro x hx
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hx
    have := mem_Icc.mp (hsub h3)
    have hy : N+1-(x+2*d)+d=N+1-(x+d) := by omega
    have hz : N+1-(x+2*d)+2*d=N+1-x := by omega
    exact mem_filter.mpr ⟨hrev _ h3,hy.symm ▸ hrev _ h2,hz.symm ▸ hrev _ h1⟩
  · intro x hx y hy he
    have := mem_Icc.mp (hsub (mem_filter.mp hx).2.2)
    have := mem_Icc.mp (hsub (mem_filter.mp hy).2.2)
    dsimp at he
    omega

end AmbientTemplate

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H2_R2
open Finset
open scoped BigOperators Classical

/-- When every periodic test fails, a large reflected third moment pays for the
size term. The remaining estimate has only the input's squared triple counts. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < A.card ^ 3 →
    4 * N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    N ^ 2 ≤ 4 * A.card ^ 3 →
    (rothNumberNat N)^2 < A.card*N →
    (N : ℝ) * Real.exp (-8*Real.sqrt (Real.log N)) < (A.card : ℝ) →
    let F (D : Finset ℕ) (t : ℕ) := A.filter (fun a => ∃ b ∈ D, a+b=t)
    let E (D : Finset ℕ) := ∑ t ∈ Icc 2 (2*N), (F D t).card^3
    let Q (U : Finset ℕ) (d : ℕ) := (U.filter (fun a => a+d ∈ U ∧ a+2*d ∈ U)).card
    let J := (Icc 1 N)
    let B := A.image (fun x => N+1-x)
    N*E A < A.card^5 →
    (∀ q : ℕ, 0 < q → ∀ S : Finset (ZMod q), S.Nonempty →
      (∀ x ∈ S, ∀ y ∈ S, 2*y-x ∈ S → x=y) →
      K*N*S.card^2 < q^2*(A.card+∑ d ∈ J.filter (fun d => q ∣ d), Q A d)) →
    A.card^5 ≤ N*E B →
      A.card^3*(∑ d ∈ J, (Q A d)^2) ≤ K*N*E B

/-- Find an asymmetric template when every periodic test fails
and both the sum and difference third moments of the input are low. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < A.card ^ 3 →
    4 * N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    N ^ 2 ≤ 4 * A.card ^ 3 →
    (rothNumberNat N)^2 < A.card*N →
    (N : ℝ) * Real.exp (-8*Real.sqrt (Real.log N)) < (A.card : ℝ) →
    let F (D : Finset ℕ) (t : ℕ) := A.filter (fun a => ∃ b ∈ D, a+b=t)
    let E (D : Finset ℕ) := ∑ t ∈ Icc 2 (2*N), (F D t).card^3
    let Q (U : Finset ℕ) (d : ℕ) := (U.filter (fun a => a+d ∈ U ∧ a+2*d ∈ U)).card
    let R (D : Finset ℕ) := ∑ d ∈ Icc 1 N, Q A d * Q D d
    let J := (Icc 1 N)
    let B := A.image (fun x => N+1-x)
    N*E A < A.card^5 →
    (∀ q : ℕ, 0 < q → ∀ S : Finset (ZMod q), S.Nonempty →
      (∀ x ∈ S, ∀ y ∈ S, 2*y-x ∈ S → x=y) →
      K*N*S.card^2 < q^2*(A.card+∑ d ∈ J.filter (fun d => q ∣ d), Q A d)) →
    N*E B < A.card^5 → ∃ D ⊆ Icc 1 N, D.Nonempty ∧
      A.card^3*(A.card*D.card + R D) ≤ K*N*E D

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1.H2 := by
  classical
  rintro ⟨k₁,h₁⟩ ⟨k₂,h₂⟩
  let L := max 1 (max k₁ k₂)
  let K := max (4*L) (max (1+k₁) k₂)
  refine ⟨K,?_⟩
  intro N A hN hA h4 hI hsize hmany hsum hden hRoth hexp F E Q R hlow
  let J := Icc 1 N
  let B := A.image (fun x => N+1-x)
  have ha : A.Nonempty := by
    by_contra! he
    rw [he,card_empty] at hsize
    omega
  have extend {k : ℕ} {D : Finset ℕ} (h : A.card^3*(A.card*D.card+R D) ≤ k*N*E D)
      (hk : k ≤ K) : A.card^3*(A.card*D.card+R D) ≤ K*N*E D :=
    h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk))
  by_cases hperiod : ∃ q : ℕ, 0 < q ∧ ∃ S : Finset (ZMod q), S.Nonempty ∧
      (∀ x ∈ S, ∀ y ∈ S, 2*y-x ∈ S → x=y) ∧
      q^2*(A.card+∑ d ∈ J.filter (fun d => q ∣ d), Q A d) ≤ L*N*S.card^2
  · obtain ⟨q,hq,S,hs,hfree,h⟩ := hperiod
    let _ : NeZero q := ⟨Nat.ne_of_gt hq⟩
    obtain ⟨D,hD,hn,hc⟩ := AmbientTemplate.periodic hN hA S hs hfree L h
    exact ⟨D,hD,hn,extend hc (Nat.le_max_left ..)⟩
  have hper (k : ℕ) (hk : k ≤ L) (q : ℕ) (hq : 0<q) (S : Finset (ZMod q)) (hs : S.Nonempty)
      (hf : ∀ x ∈ S, ∀ y ∈ S, 2*y-x ∈ S → x=y) :
      k*N*S.card^2 < q^2*(A.card+∑ d ∈ J.filter (fun d => q ∣ d), Q A d) := by
    apply Nat.lt_of_not_ge
    intro hc
    exact hperiod ⟨q,hq,S,hs,hf,hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk))⟩
  have hp1 := hper k₁ ((Nat.le_max_left ..).trans (Nat.le_max_right ..))
  have hp2 := hper k₂ ((Nat.le_max_right ..).trans (Nat.le_max_right ..))
  by_cases href : A.card^5 ≤ N*E B
  · obtain ⟨hb,hn,hcard,hq⟩ := AmbientTemplate.reflect_pairs hA ha
    have htrace : R B ≤ ∑ d ∈ J, (Q A d)^2 := by
      apply sum_le_sum
      intro d _
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (hq d)
    have hx := h₁ N A hN hA h4 hI hsize hmany hsum hden hRoth hexp hlow hp1 href
    refine ⟨B,hb,hn,extend (k := 1+k₁) ?_ ((Nat.le_max_left ..).trans (Nat.le_max_right ..))⟩
    calc _ = A.card^5 + A.card^3*R B := by change B.card=A.card at hcard; rw [hcard]; ring
         _ ≤ N*E B+k₁*N*E B := Nat.add_le_add href ((Nat.mul_le_mul_left _ htrace).trans hx)
         _ = _ := by ring
  · obtain ⟨D,hD,hn,hc⟩ := h₂ N A hN hA h4 hI hsize hmany hsum hden hRoth hexp hlow hp2 (Nat.lt_of_not_ge href)
    exact ⟨D,hD,hn,extend hc ((Nat.le_max_right ..).trans (Nat.le_max_right ..))⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H2_R2
