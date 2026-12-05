import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1

/-!
A cyclic pattern at a short modulus can have higher density than at the ambient modulus.
An integer triple in its translated preimage must have spacing divisible by the modulus.
A maximal disjoint collection of such triples gives a cover by at most three vertices
per member. Consequently every modulus with a sufficiently dense cyclic pattern either
gives the required subset or forces a packing of more than one sixth of the population
in vertex-disjoint triples (counting triples).
-/

open Finset

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1

/-- The residual case has many vertex-disjoint collapsed triples at every useful modulus. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    let S := (A ×ˢ A).image (fun p => p.1+p.2)
    S.card^2 ≤ N*A.card → N^3 < A.card^4 →
    (∀ D : Finset (ZMod (2*N+1)), ThreeAPFree (D : Set (ZMod (2*N+1))) →
      N*D.card^2 < A.card*(2*N+1)^2) →
    N*A.card^3 < S.card^2 * (∑ t ∈ Icc 1 N, (A.filter (fun x => x+t ∈ A ∧ x+2*t ∈ A)).card^2) →
    (∀ m : ℕ, 0 < m → m ≤ N → ∀ D : Finset (ZMod m), ThreeAPFree (D : Set (ZMod m)) →
      A.card*m^2 ≤ N*D.card^2 →
      ∃ P : Finset (Finset ℕ), (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
        (∀ e ∈ P, ∃ a t : ℕ, 0 < t ∧ m ∣ t ∧ a ∈ A ∧ a+t ∈ A ∧ a+2*t ∈ A ∧
          e = {a,a+t,a+2*t}) ∧ A.card < 6*P.card) →
    ∃ B ⊆ A, B.Nonempty ∧
      (∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∉ B) ∧
      A.card^3 ≤ L*N*B.card^2

/-- A matching in a finite family of triples whose union meets every triple. -/
def H2 : Prop :=
  ∀ F : Finset (Finset ℕ), (∀ e ∈ F, e.Nonempty ∧ e.card ≤ 3) →
    ∃ P ⊆ F, (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
      (P.biUnion id).card ≤ 3*P.card ∧ ∀ e ∈ F, ∃ x ∈ e, x ∈ P.biUnion id

theorem extract {m N : ℕ} (hm : 0 < m) (A C : Finset ℕ)
    (hC : 2*C.card ≤ A.card) (D : Finset (ZMod m)) (hD : ThreeAPFree (D : Set (ZMod m)))
    (hden : A.card*m^2 ≤ N*D.card^2)
    (hit : ∀ a t : ℕ, 0 < t → m ∣ t → a ∈ A → a+t ∈ A → a+2*t ∈ A →
      a ∈ C ∨ a+t ∈ C ∨ a+2*t ∈ C) :
    ∃ B ⊆ A, (∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∉ B) ∧
      A.card^3 ≤ 4*N*B.card^2 := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  let U := A \ C
  obtain ⟨g, hg⟩ := OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1.exists_translate_pullback U D (fun a : ℕ => (a : ZMod m))
  let B := U.filter (fun a : ℕ => (a : ZMod m) + g ∈ D)
  have hB (a : ℕ) (ha : a ∈ B) : a ∈ A ∧ a ∉ C := mem_sdiff.mp (mem_filter.mp ha).1
  have hcol (a : ℕ) (ha : a ∈ B) : (a : ZMod m) + g ∈ D := (mem_filter.mp ha).2
  refine ⟨B, fun a ha => (hB a ha).1, ?_, ?_⟩
  · intro a t ht ha hb hc
    have eq := hD (hcol _ ha) (hcol _ hb) (hcol _ hc) (by push_cast; ring)
    have heq : (a : ZMod m) = ((a+t : ℕ) : ZMod m) := add_right_cancel eq
    have hd : m ∣ t := by simpa [Nat.cast_add, ZMod.natCast_eq_zero_iff] using heq
    rcases hit a t ht hd (hB _ ha).1 (hB _ hb).1 (hB _ hc).1 with h | h | h
    · exact (hB _ ha).2 h
    · exact (hB _ hb).2 h
    · exact (hB _ hc).2 h
  · have hhalf : A.card ≤ 2*U.card := by
      have hs : A.card ≤ U.card+C.card := card_le_card_sdiff_add_card
      omega
    have hcount : U.card*D.card ≤ m*B.card := by simpa only [B, ZMod.card] using hg
    have hprod : A.card*D.card ≤ 2*(m*B.card) := by
      calc
        _ ≤ (2*U.card)*D.card := Nat.mul_le_mul_right _ hhalf
        _ = 2*(U.card*D.card) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hcount
    refine Nat.le_of_mul_le_mul_left (c := m^2) ?_ (by positivity)
    calc
      m^2*A.card^3 = A.card^2*(A.card*m^2) := by ring
      _ ≤ A.card^2*(N*D.card^2) := Nat.mul_le_mul_left _ hden
      _ = N*(A.card*D.card)^2 := by ring
      _ ≤ N*(2*(m*B.card))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod 2)
      _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1.H2 := by
  classical
  rintro ⟨L, hL⟩ pack
  refine ⟨max L 4, ?_⟩
  intro N A hN hA hfree hflat hrich S hsmall hden hamb hmoment
  have positive : 0 < A.card := by
    obtain ⟨p,hp⟩ := card_pos.mp (hN.trans hrich)
    exact card_pos.mpr ⟨p.1,(mem_product.mp (mem_filter.mp hp).1).1⟩
  by_cases hall : ∀ m : ℕ, 0 < m → m ≤ N → ∀ D : Finset (ZMod m), ThreeAPFree (D : Set (ZMod m)) →
      A.card*m^2 ≤ N*D.card^2 →
      ∃ P : Finset (Finset ℕ), (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
        (∀ e ∈ P, ∃ a t : ℕ, 0 < t ∧ m ∣ t ∧ a ∈ A ∧ a+t ∈ A ∧ a+2*t ∈ A ∧
          e = {a,a+t,a+2*t}) ∧ A.card < 6*P.card
  · obtain ⟨B,hBA,hne,hb,hsize⟩ := hL N A hN hA hfree hflat hrich hsmall hden hamb hmoment hall
    exact ⟨B,hBA,hne,hb,hsize.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _)))⟩
  · push Not at hall
    obtain ⟨m,hm,_,D,hD,hd,hnopack⟩ := hall
    let F := A.powerset.filter (fun e => ∃ a t : ℕ, 0 < t ∧ m ∣ t ∧ a ∈ A ∧
      a+t ∈ A ∧ a+2*t ∈ A ∧ e = {a,a+t,a+2*t})
    have triple (e) (he : e ∈ F) := (mem_filter.mp he).2
    have hF : ∀ e ∈ F, e.Nonempty ∧ e.card ≤ 3 := by
      intro e he
      obtain ⟨a,t,_,_,_,_,_,rfl⟩ := triple e he
      exact ⟨⟨a,by simp⟩,card_le_three⟩
    obtain ⟨P,hPF,hdis,hcard,hhit⟩ := pack F hF
    have htrip := fun e (he : e ∈ P) => triple e (hPF he)
    have hlim : 6*P.card ≤ A.card := hnopack P hdis htrip
    obtain ⟨B,hBA,hb,hsize⟩ := extract hm A (P.biUnion id) (by omega) D hD hd (by
      intro a t ht hmt ha hb hc
      let e : Finset ℕ := {a,a+t,a+2*t}
      have he : e ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))),
        a,t,ht,hmt,ha,hb,hc,rfl⟩
      obtain ⟨x,hx,h⟩ := hhit e he
      simp only [e,mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> tauto)
    have hne : B.Nonempty := by
      apply card_pos.mp
      by_contra! hz
      have he := Nat.eq_zero_of_le_zero hz
      simp [he, positive.ne'] at hsize
    exact ⟨B,hBA,hne,hb,hsize.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _)))⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1

