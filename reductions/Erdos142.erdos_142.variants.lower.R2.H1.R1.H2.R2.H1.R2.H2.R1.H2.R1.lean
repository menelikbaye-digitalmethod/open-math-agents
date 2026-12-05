import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1
import Mathlib

/-!
Averaging an ambient extremal three-term-progression-free set against A
gives a relative Roth bound in every interval. In particular the modular
witness exists with m=1 and k=0 whenever N |A| is at most r₃(N)².
Behrend's explicit lower bound makes this applicable whenever
|A| ≤ N exp(-8 sqrt(log N)). The dense case is isolated as an estimate
for the Roth number of A itself. A relative version of the parent's
alteration argument proves the converse with a factor of 256.
-/

namespace Extract142

open Finset

theorem reflected {N : ℕ} (hN : 0 < N) (A S : Finset ℕ) (hA : A ⊆ Icc 1 N)
    (hS : S ⊆ Icc 1 N)
    (hfree : ∀ x d : ℕ, 0 < d → x ∈ S → x+d ∈ S → x+2*d ∉ S) :
    ∃ B ⊆ A, A.card * S.card ≤ (2*N)*B.card ∧
      (∀ x d : ℕ, 0 < d → x ∈ B → x+d ∈ B → x+2*d ∉ B) := by
  classical
  let total := A.card * S.card
  by_cases hz : total = 0
  · exact ⟨∅, empty_subset _, by simpa [total] using hz.le, by simp⟩
  let pairs := A ×ˢ S
  let f : ℕ × ℕ → ℕ := fun z => z.1 + z.2
  have maps : ∀ z ∈ pairs, f z ∈ Icc 1 (2*N) := by
    intro z hz'
    obtain ⟨ha, hs⟩ := mem_product.mp hz'
    have ha' := mem_Icc.mp (hA ha)
    have hs' := mem_Icc.mp (hS hs)
    exact mem_Icc.mpr (by dsimp [f]; omega)
  have denom : 0 < 2*N := by omega
  have avg : (Icc 1 (2*N)).card * ((total-1)/(2*N)) < pairs.card := by
    have hm := Nat.div_mul_le_self (total-1) (2*N)
    rw [Nat.mul_comm] at hm
    simp only [Nat.card_Icc, Nat.add_sub_cancel, pairs, card_product]
    change 2*N * ((total-1)/(2*N)) < total
    omega
  obtain ⟨c, _, hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps avg
  let fiber := pairs.filter (fun z => f z = c)
  let B := fiber.image Prod.fst
  have in_fiber {z : ℕ × ℕ} (hz' : z ∈ fiber) : z.1 ∈ A ∧ z.2 ∈ S ∧ z.1+z.2 = c := by
    obtain ⟨hp, he⟩ := mem_filter.mp hz'
    obtain ⟨ha, hs⟩ := mem_product.mp hp
    exact ⟨ha, hs, he⟩
  have cardB : B.card = fiber.card := by
    apply card_image_of_injOn
    intro z hz' w hw hzw
    have he := (in_fiber hz').2.2
    have he' := (in_fiber hw).2.2
    exact Prod.ext hzw (by change z.1 = w.1 at hzw; omega)
  refine ⟨B, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz', rfl⟩ := mem_image.mp hx
    exact (in_fiber hz').1
  · change total ≤ 2*N*B.card
    rw [cardB]
    have hh := (Nat.div_lt_iff_lt_mul denom).mp hc
    change total-1 < fiber.card*(2*N) at hh
    rw [Nat.mul_comm] at hh
    omega
  · intro x d hd hx hy hz'
    have reflected_mem {u : ℕ} (hu : u ∈ B) : ∃ s ∈ S, u+s = c := by
      obtain ⟨z, hz'', rfl⟩ := mem_image.mp hu
      exact ⟨z.2, (in_fiber hz'').2⟩
    obtain ⟨s, hs, hsc⟩ := reflected_mem hx
    obtain ⟨t, ht, htc⟩ := reflected_mem hy
    obtain ⟨v, hv, hvc⟩ := reflected_mem hz'
    exact hfree v d hd hv (by rwa [show v+d=t by omega]) (by rwa [show v+2*d=s by omega])

end Extract142

open Finset

namespace Extract142

theorem free_iff_no_positive_step (S : Finset ℕ) :
    ThreeAPFree (S : Set ℕ) ↔
    ∀ x d : ℕ, 0 < d → x ∈ S → x+d ∈ S → x+2*d ∉ S := by
  constructor
  · intro h x d hd hx hy hz
    have he := h hx hy hz (show x+(x+2*d) = (x+d)+(x+d) by omega)
    omega
  · intro h x hx y hy z hz he
    by_contra hxy
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hm : x+(y-x) = y := by omega
      have ht : x+2*(y-x) = z := by omega
      exact h x (y-x) (by omega) hx (by rwa [hm]) (by rwa [ht])
    · have hm : z+(y-z) = y := by omega
      have ht : z+2*(y-z) = x := by omega
      exact h z (y-z) (by omega) hz (by rwa [hm]) (by rwa [ht])

theorem interval_roth (N : ℕ) : addRothNumber (Icc 1 N) = rothNumberNat N := by
  have he : Icc 1 N = Ico 1 (N+1) := by ext x; simp
  rw [he, addRothNumber_Ico]
  simp

theorem sparse_bound {a s n r : ℕ} (hn : 0 < n) (h : a*s ≤ 2*n*r)
    (hs : n*a ≤ s^2) : a^3 ≤ 4*n*r^2 := by
  apply Nat.le_of_mul_le_mul_left (c := n) _ hn
  calc
    n*a^3 = a^2*(n*a) := by ring
    _ ≤ a^2*s^2 := Nat.mul_le_mul_left _ hs
    _ = (a*s)^2 := by ring
    _ ≤ (2*n*r)^2 := Nat.pow_le_pow_left h _
    _ = n*(4*n*r^2) := by ring

theorem free_witness {N D : ℕ} (A : Finset ℕ) (ha : 0 < A.card)
    (hsize : A.card^3 ≤ D*N*(addRothNumber A)^2) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k : ℕ, 0 < m ∧ m ≤ 12^k ∧
      A.card^3 * 9^k * (B.card + ((B ×ˢ Icc 1 N).filter
        (fun p => p.1+p.2∈B ∧ p.1+2*p.2∈B ∧ m ∣ p.2)).card) ≤ D*N*B.card^3 := by
  obtain ⟨B,hBA,hc,hfree⟩ := addRothNumber_spec A
  rw [← hc] at hsize
  have hb : B.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! hz
    have hb0 : B.card = 0 := by omega
    have hzero : A.card^3 ≤ 0 := by simpa only [hb0, Nat.zero_pow (by decide : 0 < 2), Nat.mul_zero] using hsize
    have hpos : 0 < A.card^3 := pow_pos ha _
    omega
  refine ⟨B,hBA,hb,1,0,by decide,by decide,?_⟩
  have hempty : (B ×ˢ Icc 1 N).filter
      (fun p => p.1+p.2∈B ∧ p.1+2*p.2∈B ∧ 1 ∣ p.2) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hprod,hmid,hend,-⟩ := Finset.mem_filter.mp hp
    obtain ⟨hstart,hd⟩ := Finset.mem_product.mp hprod
    exact ((free_iff_no_positive_step B).mp hfree) p.1 p.2 (mem_Icc.mp hd).1 hstart hmid hend
  simp only [hempty, card_empty, Nat.add_zero, pow_zero, Nat.mul_one]
  calc
    _ ≤ (D*N*B.card^2)*B.card := Nat.mul_le_mul_right _ hsize
    _ = _ := by ring

end Extract142

namespace Extract142

theorem behrend_threshold {N a : ℕ}
    (ha : (a : ℝ) ≤ N * Real.exp (-8 * Real.sqrt (Real.log N))) :
    N*a ≤ (rothNumberNat N)^2 := by
  let s := Real.sqrt (Real.log (N : ℝ))
  have hexp : Real.exp (-8*s) = (Real.exp (-4*s))^2 := by
    rw [show -8*s = -4*s + -4*s by ring, Real.exp_add, pow_two]
  change (a : ℝ) ≤ (N : ℝ) * Real.exp (-8*s) at ha
  rw [hexp] at ha
  have hr := Behrend.roth_lower_bound (N := N)
  change (N : ℝ) * Real.exp (-4*s) ≤ (rothNumberNat N : ℝ) at hr
  have hs : ((N : ℝ) * Real.exp (-4*s))^2 ≤ (rothNumberNat N : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) hr 2
  have hm := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg N)
  exact_mod_cast (show (N : ℝ) * a ≤ (rothNumberNat N : ℝ)^2 by nlinarith only [hm, hs])

end Extract142

/- The modular extraction budget bounds the largest three-free subset of the input from below.
The deletion argument of `Cross142.alteration` applies inside the input set itself. -/

namespace Extract142
open Finset

theorem cap_no_triple {A : Finset ℕ} (X : Finset ℕ) (hX : X ⊆ A)
    (hfree : ∀ a d : ℕ, 0 < d → a ∈ X → a+d ∈ X → a+2*d ∉ X) :
    X.card ≤ addRothNumber A := by
  apply ThreeAPFree.le_addRothNumber _ hX
  intro a ha b hb c hc heq
  change a ∈ X at ha
  change b ∈ X at hb
  change c ∈ X at hc
  rcases lt_trichotomy a b with h | h | h
  · have h' := hfree a (b-a) (by omega) ha
    exact False.elim (h' (by rwa [show a+(b-a)=b by omega]) (by rwa [show a+2*(b-a)=c by omega]))
  · exact h
  · have h' := hfree c (b-c) (by omega) hc
    exact False.elim (h' (by rwa [show c+(b-c)=b by omega]) (by rwa [show c+2*(b-c)=a by omega]))

/-- Relative version of the upstream Cross142.alteration deletion argument. -/
theorem relative_alteration {q : ℕ} (A B : Finset ℕ) (c : ℕ → Fin q) (E : Finset (ℕ × ℕ))
    (hB : B ⊆ A)
    (hcover : ∀ a d : ℕ, 0 < d → a ∈ B → a+d ∈ B → a+2*d ∈ B →
      c a = c (a+d) → c (a+d) = c (a+2*d) → (a,d) ∈ E) :
    B.card ^ 3 ≤ 64 * (q * addRothNumber A) ^ 2 * (B.card + E.card) := by
  classical
  let edge (e : ℕ × ℕ) : Finset ℕ := {e.1, e.1+e.2, e.1+2*e.2}
  let G := E.filter fun e => 0 < e.2 ∧ edge e ⊆ B
  have hsub (e) (he : e ∈ G) : edge e ⊆ B := (Finset.mem_filter.mp he).2.2
  have hcard (e) (he : e ∈ G) : (edge e).card = 3 := by
    have hd : 0 < e.2 := (Finset.mem_filter.mp he).2.1
    have h1 : e.1 ≠ e.1+e.2 := by omega
    have h2 : e.1 ≠ e.1+2*e.2 := by omega
    have h3 : e.1+e.2 ≠ e.1+2*e.2 := by omega
    dsimp [edge]
    rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_insert, Finset.mem_singleton] using not_or_intro h1 h2),
      Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using h3)]
    simp
  have hremove (S : Finset ℕ) (hS : S ⊆ B) :
      S.card ≤ q * addRothNumber A + (G.filter (fun e => edge e ⊆ S)).card := by
    let bad := G.filter fun e => edge e ⊆ S
    let T := S \ bad.image Prod.fst
    have hTS : T ⊆ S := Finset.sdiff_subset
    have hfib (i : Fin q) : (T.filter (fun x => c x = i)).card ≤ addRothNumber A := by
      apply cap_no_triple _ ((Finset.filter_subset _ _).trans (hTS.trans (hS.trans hB)))
      intro a d hd ha hb hc
      obtain ⟨haT, haI⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbT, hbI⟩ := Finset.mem_filter.mp hb
      obtain ⟨hcT, hcI⟩ := Finset.mem_filter.mp hc
      have hex : (a,d) ∈ E := hcover a d hd (hS (hTS haT)) (hS (hTS hbT))
        (hS (hTS hcT)) (haI.trans hbI.symm) (hbI.trans hcI.symm)
      have hsEdge : edge (a,d) ⊆ S := by
        simpa only [edge, Finset.insert_subset_iff, Finset.singleton_subset_iff] using
          (And.intro (hTS haT) (And.intro (hTS hbT) (hTS hcT)))
      have hbad : (a,d) ∈ bad := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hex, hd, hsEdge.trans hS⟩, hsEdge⟩
      exact (Finset.mem_sdiff.mp haT).2 (Finset.mem_image.mpr ⟨(a,d), hbad, rfl⟩)
    have hT : T.card ≤ q * addRothNumber A := by
      calc
        _ = ∑ i : Fin q, (T.filter (fun x => c x = i)).card := by
          simpa using (Finset.sum_card_fiberwise_eq_card_filter T Finset.univ c).symm
        _ ≤ ∑ _i : Fin q, addRothNumber A := Finset.sum_le_sum fun i _ => hfib i
        _ = _ := by simp
    exact (Finset.card_le_card_sdiff_add_card (s := S) (t := bad.image Prod.fst)).trans
      (Nat.add_le_add hT Finset.card_image_le)
  exact (Cross142.triple_alteration B G edge _ hsub hcard hremove).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Finset.card_le_card (Finset.filter_subset _ _)) _))


open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1 in
theorem budget_gives_cap {L N : ℕ} {A B : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (hBA : B ⊆ A) (hB : B.Nonempty) {m k : ℕ} (hm : 0 < m) (hk : m ≤ 12^k)
    (hbud : A.card^3 * 9^k * (B.card + ((B ×ˢ Icc 1 N).filter
      (fun p => p.1+p.2∈B ∧ p.1+2*p.2∈B ∧ m ∣ p.2)).card) ≤ L*N*B.card^3) :
    A.card^3 ≤ (256*L)*N*(addRothNumber A)^2 := by
  classical
  obtain ⟨c,hc⟩ := cyclic_palette radixPalette k m hm hk
  let E := (B ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈B ∧ p.1+2*p.2∈B ∧ m ∣ p.2)
  have hcov : ∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∈ B →
      c a = c (a+t) → c (a+t) = c (a+2*t) → (a,t) ∈ E := by
    intro a t ht ha hb hd hxy hyz
    have hle := (mem_Icc.mp (hA (hBA hd))).2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_Icc.mpr ⟨ht,by omega⟩⟩,hb,hd,hc a t hxy hyz⟩
  have halt := relative_alteration A B c E hBA hcov
  have hp : (3^k : ℕ)^2 = 9^k := by rw [pow_two, ← mul_pow]; rfl
  have hbound : B.card^3 ≤ 256*(addRothNumber A)^2 * (9^k*(B.card+E.card)) := by
    calc
      _ ≤ 64 * ((2 * 3^k) * addRothNumber A)^2 * (B.card + E.card) := halt
      _ = 256*(addRothNumber A)^2 * (9^k*(B.card+E.card)) := by
        rw [mul_pow, mul_pow, hp]
        ring
  change A.card^3 * 9^k * (B.card + E.card) ≤ L*N*B.card^3 at hbud
  apply Nat.le_of_mul_le_mul_right (c := B.card^3) _ (pow_pos (card_pos.mpr hB) _)
  calc
    _ ≤ A.card^3 * (256*(addRothNumber A)^2 * (9^k*(B.card+E.card))) :=
      Nat.mul_le_mul_left _ hbound
    _ = 256*(addRothNumber A)^2 * (A.card^3 * 9^k * (B.card + E.card)) := by ring
    _ ≤ 256*(addRothNumber A)^2 * (L*N*B.card^3) := Nat.mul_le_mul_left _ hbud
    _ = _ := by ring

open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1 in
theorem extraction_gives_cap (hextract : H2) :
    ∃ L : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
      (A : Set ℕ).IsAPOfLengthFree 4 →
      (∀ t M : ℕ, 0 < M → M < N →
        N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
      N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
      N*A.card < ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 →
      A.card^3 ≤ (256*L)*N*(addRothNumber A)^2 := by
  obtain ⟨L, h⟩ := hextract
  refine ⟨L, ?_⟩
  intro N A hN hA hf hi ht hs
  obtain ⟨B, hBA, hB, m, k, hm, hk, hab⟩ := h N A hN hA hf hi ht hs
  exact budget_gives_cap hA hBA hB hm hk hab

end Extract142

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R1

open Finset Extract142

/-- Reflection against an extremal ambient set gives a relative Roth bound for every subset of an interval. -/
def H1 : Prop := ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    A.card * rothNumberNat N ≤ 2*N*addRothNumber A

/-- The remaining case is an independence-number estimate above the ambient Roth-density threshold. -/
def H2 : Prop := ∃ D : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    N*A.card < ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 →
    (rothNumberNat N)^2 < N*A.card →
    A.card^3 ≤ D*N*(addRothNumber A)^2

theorem ambient_average : H1 := by
  intro N A hN hA
  obtain ⟨S,hS,hcard,hfree⟩ := addRothNumber_spec (Icc 1 N)
  obtain ⟨B,hBA,hsize,hB⟩ :=
    reflected hN A S hA hS ((free_iff_no_positive_step S).mp hfree)
  rw [hcard, interval_roth] at hsize
  exact hsize.trans (Nat.mul_le_mul_left _ (((free_iff_no_positive_step B).mpr hB).le_addRothNumber hBA))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1.H2 := by
  rintro havg ⟨D,hlarge⟩
  refine ⟨max 4 D, ?_⟩
  intro N A hN hA hf hflat ht hsum
  have ha : 0 < A.card := by
    apply Finset.card_pos.mpr
    by_contra! hempty
    simp [hempty] at ht
  apply free_witness A ha
  by_cases h : N*A.card ≤ (rothNumberNat N)^2
  · exact (sparse_bound hN (havg N A hN hA) h).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left 4 D)))
  · exact (hlarge N A hN hA hf hflat ht hsum (lt_of_not_ge h)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right 4 D)))

theorem dense_iff_modular :
    H2 ↔ OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1.H2 := by
  refine ⟨main ambient_average, ?_⟩
  intro h
  obtain ⟨L, hcap⟩ := extraction_gives_cap h
  exact ⟨256*L, fun N A hN hA hf hflat ht hs _ => hcap N A hN hA hf hflat ht hs⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R1
