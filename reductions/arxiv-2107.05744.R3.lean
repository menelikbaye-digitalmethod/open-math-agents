import OMAStatements.S_arxiv_2107_05744

-- Credit: @pmaster (Peter)

open Finset
open OMA.S_arxiv_2107_05744
open scoped BigOperators

namespace OMA.R_arxiv_2107_05744_R3

variable {p : ℕ} [Fact p.Prime]

theorem mem_missing (S : Finset (GroupPoints p)) (t : GroupPoints p) :
    t ∈ (S.offDiag.image fun q => q.1 - q.2)ᶜ ↔ t = 0 ∨ ¬ ∃ x ∈ S, ∃ y ∈ S, t = x - y := by
  classical
  rw [Finset.mem_compl]
  constructor
  · intro hn
    by_cases hz : t = 0
    · exact Or.inl hz
    · right
      rintro ⟨x, hx, y, hy, ht⟩
      apply hn
      refine Finset.mem_image.mpr ⟨(x,y), Finset.mem_offDiag.mpr ⟨hx,hy,?_⟩, ht.symm⟩
      change x ≠ y
      exact fun he => hz (ht.trans (sub_eq_zero.mpr he))
  · intro h hmem
    obtain ⟨⟨x,y⟩, hxy, ht⟩ := Finset.mem_image.mp hmem
    obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hxy
    change x-y = t at ht
    rcases h with hz | hn
    · exact hne (sub_eq_zero.mp (ht.trans hz))
    · exact hn ⟨x,hx,y,hy,ht.symm⟩

theorem diff_inj (S : Finset (GroupPoints p)) (hSid : IsSidon S) :
    Set.InjOn (fun q : GroupPoints p × GroupPoints p => q.1-q.2) ↑S.offDiag := by
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd heq
  obtain ⟨ha,hb,hab'⟩ := Finset.mem_offDiag.mp hab
  obtain ⟨hc,hd,_⟩ := Finset.mem_offDiag.mp hcd
  change a-b = c-d at heq
  have hs : a+d = c+b := sub_eq_sub_iff_add_eq_add.mp heq
  rcases hSid a ha d hd c hc b hb hs with h | h
  · exact Prod.ext h.1 h.2.symm
  · exact (hab' h.1).elim

theorem missing_card (S : Finset (GroupPoints p)) (hcard : S.card = p)
    (hSid : IsSidon S) : ((S.offDiag.image fun q => q.1 - q.2)ᶜ).card = p := by
  classical
  have hle : p ≤ p*p := Nat.le_mul_self p
  rw [Finset.card_compl, Finset.card_image_of_injOn (diff_inj S hSid),
    Finset.offDiag_card, hcard, Fintype.card_prod, ZMod.card]
  omega

def H1 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], 5 ≤ q →
    ∀ S : Finset (GroupPoints q), S.card = q → IsSidon S →
      ∃ a b : ZMod q, (a ≠ 0 ∨ b ≠ 0) ∧ (
        let π : GroupPoints q → ZMod q := fun z => a*z.1+b*z.2
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → π x = π y →
            ∀ z ∈ S, ∀ w ∈ S, z ≠ w → π z = π w →
              (x = z ∧ y = w) ∨ (x = w ∧ y = z))

def H2 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], 5 ≤ q →
    ∀ S : Finset (GroupPoints q), S.card = q → IsSidon S →
      ∀ a b : ZMod q, (a ≠ 0 ∨ b ≠ 0) → ¬ (
        let π : GroupPoints q → ZMod q := fun z => a*z.1+b*z.2
        ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ π a = π b ∧
            ∀ x ∈ S, ∀ y ∈ S, x ≠ y → π x = π y →
              (x = a ∧ y = b) ∨ (x = b ∧ y = a))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2107_05744.main := by
  classical
  intro sparse gap
  let missing {p : ℕ} [Fact p.Prime] (S : Finset (GroupPoints p)) := (S.offDiag.image fun q => q.1 - q.2)ᶜ
  let HasOneCollision {p : ℕ} [Fact p.Prime] (S : Finset (GroupPoints p)) (π : GroupPoints p → ZMod p) : Prop :=
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ π a = π b ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → π x = π y →
        (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  let AtMostOneCollision {p : ℕ} [Fact p.Prime] (S : Finset (GroupPoints p)) (π : GroupPoints p → ZMod p) : Prop :=
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → π x = π y →
      ∀ z ∈ S, ∀ w ∈ S, z ≠ w → π z = π w →
        (x = z ∧ y = w) ∨ (x = w ∧ y = z)
  let scalarProjection {p : ℕ} [Fact p.Prime] (a b : ZMod p) : GroupPoints p →+ ZMod p :=
    { toFun := fun z => a * z.1 + b * z.2
      map_zero' := by change a*0+b*0=0; simp
      map_add' := fun x y => by
        change a*(x.1+y.1)+b*(x.2+y.2) = (a*x.1+b*x.2)+(a*y.1+b*y.2)
        ring }
  have scalarProjection_ker_card {p : ℕ} [Fact p.Prime] (a b : ZMod p) (hn : a ≠ 0 ∨ b ≠ 0) :
      Nat.card (scalarProjection a b).ker = p := by
    have hfield : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
    rcases hn with ha | hb
    · let e : (scalarProjection a b).ker ≃ ZMod p :=
        { toFun := fun t => t.val.2
          invFun := fun y => ⟨(-(b*y)/a,y), by
            change a*(-(b*y)/a)+b*y=0
            field_simp [ha] <;> ring⟩
          left_inv := by
            rintro ⟨⟨x,y⟩,ht⟩
            change a*x+b*y=0 at ht
            apply Subtype.ext
            apply Prod.ext
            · change -(b*y)/a=x
              apply (div_eq_iff ha).mpr
              linear_combination -ht
            · rfl
          right_inv := fun _ => rfl }
      exact (Nat.card_congr e).trans hfield
    · let e : (scalarProjection a b).ker ≃ ZMod p :=
        { toFun := fun t => t.val.1
          invFun := fun x => ⟨(x,-(a*x)/b), by
            change a*x+b*(-(a*x)/b)=0
            field_simp [hb] <;> ring⟩
          left_inv := by
            rintro ⟨⟨x,y⟩,ht⟩
            change a*x+b*y=0 at ht
            apply Subtype.ext
            apply Prod.ext
            · rfl
            · change -(a*x)/b=y
              apply (div_eq_iff hb).mpr
              linear_combination -ht
          right_inv := fun _ => rfl }
      exact (Nat.card_congr e).trans hfield
  have ncard_missingDifferences {p : ℕ} [Fact p.Prime] (S : Finset (GroupPoints p)) (hc : S.card = p)
      (hs : IsSidon S) : (missingDifferences S).ncard = p := by
    have he : missingDifferences S = (missing S : Set (GroupPoints p)) := by
      ext t
      exact (mem_missing S t).symm
    rw [he, Set.ncard_coe_finset, missing_card S hc hs]
  have missing_eq_projection_ker {p : ℕ} [Fact p.Prime] (S : Finset (GroupPoints p)) (hc : S.card = p)
      (hs : IsSidon S) (a b : ZMod p) (hn : a ≠ 0 ∨ b ≠ 0)
      (hinj : Set.InjOn (scalarProjection a b) (S : Set (GroupPoints p))) :
      ((scalarProjection a b).ker : Set (GroupPoints p)) = missingDifferences S := by
    apply Set.eq_of_subset_of_ncard_le
    · intro t ht
      change scalarProjection a b t = 0 at ht
      change t = 0 ∨ ¬ ∃ x ∈ S, ∃ y ∈ S, t = x-y
      by_cases hz : t = 0
      · exact Or.inl hz
      · right
        rintro ⟨x,hx,y,hy,rfl⟩
        rw [map_sub] at ht
        exact hz (sub_eq_zero.mpr (hinj hx hy (sub_eq_zero.mp ht)))
    · rw [ncard_missingDifferences S hc hs]
      exact (scalarProjection_ker_card a b hn).ge
    · exact Set.toFinite _
  let MissingSubgroup {p : ℕ} [Fact p.Prime] (S : Finset (GroupPoints p)) : Prop :=
    ∃ H : AddSubgroup (GroupPoints p),
      (H : Set (GroupPoints p)) = missingDifferences S ∧ Nat.card H = p
  have missingSubgroup_of_injective {p : ℕ} [Fact p.Prime] (S : Finset (GroupPoints p)) (hc : S.card = p)
      (hs : IsSidon S) (a b : ZMod p) (hn : a ≠ 0 ∨ b ≠ 0)
      (hinj : Set.InjOn (scalarProjection a b) (S : Set (GroupPoints p))) :
      MissingSubgroup S :=
    ⟨(scalarProjection a b).ker, missing_eq_projection_ker S hc hs a b hn hinj,
      scalarProjection_ker_card a b hn⟩
  have missingSubgroup_of_atMostOne_of_gap {p : ℕ} [Fact p.Prime] (S : Finset (GroupPoints p))
      (hc : S.card = p) (hs : IsSidon S) (a b : ZMod p) (hn : a ≠ 0 ∨ b ≠ 0)
      (hmost : AtMostOneCollision S (scalarProjection a b))
      (hgap : ¬ HasOneCollision S (scalarProjection a b)) : MissingSubgroup S := by
    classical
    let f := scalarProjection a b
    by_cases hw : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ f x = f y
    · obtain ⟨x,hx,y,hy,hne,he⟩ := hw
      exfalso
      apply hgap
      exact ⟨x,hx,y,hy,hne,he,fun z hz w hW hzw eq => hmost z hz w hW hzw eq x hx y hy hne he⟩
    · apply missingSubgroup_of_injective S hc hs a b hn
      intro x hx y hy he
      by_contra hne
      exact hw ⟨x,hx,y,hy,hne,he⟩
  have two_impossible (S : Finset (GroupPoints 2)) (hc : S.card = 2)
      (hs : IsSidon S) : False := by
    obtain ⟨x,y,hne,hS⟩ := Finset.card_eq_two.mp hc
    have hx : x ∈ S := by simp [hS]
    have hy : y ∈ S := by simp [hS]
    have dbl (t : GroupPoints 2) : t+t=0 := by
      apply Prod.ext
      · change t.1+t.1=0
        rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
      · change t.2+t.2=0
        rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    rcases hs x hx x hx y hy y hy ((dbl x).trans (dbl y).symm) with h | h
    · exact hne h.1
    · exact hne h.1
  have three_missingSubgroup (S : Finset (GroupPoints 3)) (hc : S.card = 3)
      (hs : IsSidon S) : MissingSubgroup S := by
    classical
    have hcard : (missing S).card = 3 := missing_card S hc hs
    obtain ⟨t,ht,ht0⟩ := Finset.exists_mem_ne (s := missing S) (by omega) (0 : GroupPoints 3)
    have hneg : -t ∈ missing S := by
      apply (mem_missing S _).mpr
      right
      rintro ⟨x,hx,y,hy,he⟩
      have hnot := ((mem_missing S t).mp ht).resolve_left ht0
      exact hnot ⟨y,hy,x,hx,by simpa using congrArg Neg.neg he⟩
    have hz : (0 : GroupPoints 3) ∈ missing S := (mem_missing S _).mpr (Or.inl rfl)
    have hscalar : ∀ z : ZMod 3, z = -z → z = 0 := by decide
    have htn : t ≠ -t := by
      intro he
      exact ht0 (Prod.ext (hscalar _ (congrArg Prod.fst he)) (hscalar _ (congrArg Prod.snd he)))
    let A : Finset (GroupPoints 3) := {0,t,-t}
    have hAnum : A.card = 3 := by
      have h0nt : (0 : GroupPoints 3) ≠ -t := fun h => ht0 (neg_eq_zero.mp h.symm)
      simp [A, ht0.symm, h0nt, htn]
    have hA : A = missing S := by
      apply Finset.eq_of_subset_of_card_le
      · intro z h
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl
        · exact hz
        · exact ht
        · exact hneg
      · omega
    have hn : t.2 ≠ 0 ∨ -t.1 ≠ 0 := by
      by_cases hy : t.2 = 0
      · exact Or.inr (fun he => ht0 (Prod.ext (neg_eq_zero.mp he) hy))
      · exact Or.inl hy
    let f := scalarProjection t.2 (-t.1)
    have hk : Nat.card f.ker = 3 := scalarProjection_ker_card _ _ hn
    have htk : f t = 0 := by change t.2*t.1 + -t.1*t.2=0; ring
    refine ⟨f.ker, Eq.symm (Set.eq_of_subset_of_ncard_le ?_ ?_), hk⟩
    · intro z h
      have hm : z ∈ missing S := (mem_missing S z).mpr h
      rw [← hA] at hm
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hm
      change f z = 0
      rcases hm with rfl | rfl | rfl
      · exact map_zero f
      · exact htk
      · simp [htk]
    · rw [ncard_missingDifferences S hc hs]
      exact hk.le
  intro q hq S hc hs
  letI : Fact q.Prime := ⟨hq⟩
  by_cases h5 : 5 ≤ q
  · obtain ⟨a,b,hn,hm⟩ := sparse q h5 S hc hs
    exact missingSubgroup_of_atMostOne_of_gap S hc hs a b hn hm (gap q h5 S hc hs a b hn)
  · have hsmall : q = 2 ∨ q = 3 := by
      have h2 := hq.two_le
      have h4 : q ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hq)
      omega
    rcases hsmall with rfl | rfl
    · exact (two_impossible S hc hs).elim
    · exact three_missingSubgroup S hc hs

end OMA.R_arxiv_2107_05744_R3
