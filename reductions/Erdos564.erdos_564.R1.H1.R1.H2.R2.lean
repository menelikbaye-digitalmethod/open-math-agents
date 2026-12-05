import OMAReductions.R_Erdos564_erdos_564_R1_H1_R1

/-!
# Finite completion certificates for three-colour triple Ramsey transfer

Credit: @William7743
Source: https://www.erdosproblems.com/564

Leave a set of triples unassigned. Each compatible monochromatic candidate
fixes the free colours on its internal triples. Two compatible candidates
of the same colour can share completions. A forest of such pairs allows one
intersection per nonroot to be subtracted from the union bound.
-/

namespace OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R2

open Finset Filter
open scoped Classical

/-- A strict counting bound produces a completion avoiding all monochromatic k-sets. -/
def H1 : Prop :=
  ∀ m k : ℕ, ∀ (U : Finset (Finset (Fin m))) (f : Finset (Fin m) → Fin 3)
    (rank : Finset (Fin m) × Fin 3 → ℕ)
    (par : Finset (Fin m) × Fin 3 → Option (Finset (Fin m) × Fin 3)),
    let I := (((univ : Finset (Fin m)).powersetCard k) ×ˢ (univ : Finset (Fin 3))).filter
      (fun a => ∀ e ∈ a.1.powersetCard 3, e ∉ U → f e = a.2)
    let A (a : Finset (Fin m) × Fin 3) := a.1.powersetCard 3 ∩ U
    let w (s : Finset (Finset (Fin m))) := 3^(U.card-s.card)
    let saving (a : Finset (Fin m) × Fin 3) := (par a).elim 0 (fun b => w (A a ∪ A b))
    (∀ a ∈ I, ∀ b, par a = some b → b ∈ I ∧ rank b < rank a ∧ b.2 = a.2) →
    (∑ a ∈ I, w (A a)) < 3^U.card + ∑ a ∈ I, saving a →
    ∃ h : Finset (Fin m) → Fin 3, (∀ e, e ∉ U → h e = f e) ∧
      ∀ S : Finset (Fin m), S.card = k → ∀ b : Fin 3,
      ∃ e ∈ S.powersetCard 3, h e ≠ b

/-- The open construction problem: turn a four-colour obstruction into a
partial three-colouring with an explicit counting certificate. -/
def H2 : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, ∀ g : Finset (Fin m) → Fin 4,
    (∀ S : Finset (Fin m), S.card = ⌈d * k⌉₊ → ∀ b : Fin 4,
      ∃ e ∈ S.powersetCard 3, g e ≠ b) →
    ∃ (U : Finset (Finset (Fin m))) (f : Finset (Fin m) → Fin 3)
      (rank : Finset (Fin m) × Fin 3 → ℕ)
      (par : Finset (Fin m) × Fin 3 → Option (Finset (Fin m) × Fin 3)),
    let I := (((univ : Finset (Fin m)).powersetCard k) ×ˢ (univ : Finset (Fin 3))).filter
      (fun a => ∀ e ∈ a.1.powersetCard 3, e ∉ U → f e = a.2)
    let A (a : Finset (Fin m) × Fin 3) := a.1.powersetCard 3 ∩ U
    let w (s : Finset (Finset (Fin m))) := 3^(U.card-s.card)
    let saving (a : Finset (Fin m) × Fin 3) := (par a).elim 0 (fun b => w (A a ∪ A b))
    (∀ a ∈ I, ∀ b, par a = some b → b ∈ I ∧ rank b < rank a ∧ b.2 = a.2) ∧
    (∑ a ∈ I, w (A a)) < 3^U.card + ∑ a ∈ I, saving a

theorem event_card {α : Type*} [DecidableEq α] (u s : Finset α) (hs : s ⊆ u) (b : Fin 3) :
    ((Finset.univ : Finset (↥u → Fin 3)).filter
      (fun f => ∀ x : ↥u, (x : α) ∈ s → f x = b)).card = 3 ^ (u.card - s.card) := by
  classical
  let e : ↥((Finset.univ : Finset (↥u → Fin 3)).filter
      (fun f => ∀ x : ↥u, (x : α) ∈ s → f x = b)) ≃ (↥(u \ s) → Fin 3) :=
    { toFun := fun f x => f.val ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩
      invFun := fun g => ⟨fun x => if hx : x.val ∈ s then b
        else g ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => dif_pos hx⟩⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext x
        change (if hx : x.val ∈ s then b else _) = f.val x
        split
        · next hx => exact ((Finset.mem_filter.mp f.property).2 x hx).symm
        · rfl
      right_inv := by
        intro g
        funext x
        change (if hx : x.val ∈ s then b else _) = g x
        rw [dif_neg (Finset.mem_sdiff.mp x.property).2] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, Finset.card_sdiff_of_subset hs, Fintype.card_fin]

theorem finset_card_biUnion_add_sum_parent_inter_le
    {β Ω : Type*} [DecidableEq β] [DecidableEq Ω]
    (I : Finset β) (E : β → Finset Ω) (par : β → Option β) (rank : β → ℕ)
    (hpar : ∀ j ∈ I, ∀ i, par j = some i → i ∈ I ∧ rank i < rank j) :
    (I.biUnion E).card +
      (∑ j ∈ I, (par j).elim 0 (fun i => (E j ∩ E i).card)) ≤
      ∑ j ∈ I, (E j).card := by
  let overlap (j : β) := (par j).elim 0 (fun i => (E j ∩ E i).card)
  change (I.biUnion E).card + (∑ j ∈ I, overlap j) ≤ ∑ j ∈ I, (E j).card
  induction I using Finset.induction_on_max_value rank with
  | empty => simp
  | insert j I hj hmax ih =>
    have hsmall : ∀ k ∈ I, ∀ i, par k = some i → i ∈ I ∧ rank i < rank k := by
      intro k hk i hki
      obtain ⟨hi, hlt⟩ := hpar k (Finset.mem_insert_of_mem hk) i hki
      refine ⟨?_, hlt⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (not_lt_of_ge (hmax k hk) hlt).elim
      · exact hi
    have hjover : overlap j ≤ (E j ∩ I.biUnion E).card := by
      cases h : par j with
      | none => simp [overlap, h]
      | some i =>
        obtain ⟨hi, hlt⟩ := hpar j (Finset.mem_insert_self j I) i h
        have hiI : i ∈ I := by
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact (lt_irrefl _ hlt).elim
          · exact hi
        simpa [overlap, h] using Finset.card_le_card
          (Finset.inter_subset_inter_left (s := E j) (Finset.subset_biUnion_of_mem E hiI))
    have hcard := Finset.card_union_add_card_inter (E j) (I.biUnion E)
    have hprev := ih hsmall
    rw [Finset.biUnion_insert, Finset.sum_insert hj, Finset.sum_insert hj]
    omega


/-- Each parent intersection can be subtracted without losing a possible completion. -/
theorem completion_certificate : H1 := by
  classical
  intro m k U f rank par
  dsimp only
  let I := (((univ : Finset (Fin m)).powersetCard k) ×ˢ (univ : Finset (Fin 3))).filter
    (fun a => ∀ e ∈ a.1.powersetCard 3, e ∉ U → f e = a.2)
  let A (a : Finset (Fin m) × Fin 3) := a.1.powersetCard 3 ∩ U
  let w (s : Finset (Finset (Fin m))) := 3^(U.card-s.card)
  let saving (a : Finset (Fin m) × Fin 3) := (par a).elim 0 (fun b => w (A a ∪ A b))
  intro hpar hsum
  change (∀ a ∈ I, ∀ b, par a = some b → b ∈ I ∧ rank b < rank a ∧ b.2 = a.2) at hpar
  change (∑ a ∈ I, w (A a)) < 3^U.card + ∑ a ∈ I, saving a at hsum
  let E (a : Finset (Fin m) × Fin 3) := (univ : Finset (↥U → Fin 3)).filter
    (fun g => ∀ x : ↥U, x.val ∈ A a → g x = a.2)
  have sub (a) : A a ⊆ U := inter_subset_right
  have single (a) : (E a).card = w (A a) := event_card U (A a) (sub a) a.2
  have pair (a b : Finset (Fin m) × Fin 3) (hb : b.2 = a.2) : (E a ∩ E b).card = w (A a ∪ A b) := by
    have h : E a ∩ E b = (univ : Finset (↥U → Fin 3)).filter
        (fun g => ∀ x : ↥U, x.val ∈ A a ∪ A b → g x = a.2) := by
      ext g
      simp only [mem_inter,E,mem_filter,mem_univ,true_and,mem_union,hb]
      exact ⟨fun ⟨u,v⟩ x hx => hx.elim (u x) (v x), fun h =>
        ⟨fun x hx => h x (Or.inl hx),fun x hx => h x (Or.inr hx)⟩⟩
    rw [h]
    exact event_card U _ (union_subset (sub a) (sub b)) a.2
  have forestBound := finset_card_biUnion_add_sum_parent_inter_le I E par rank (fun a ha b h => ⟨(hpar a ha b h).1,(hpar a ha b h).2.1⟩)
  have corr : (∑ a ∈ I, (par a).elim 0 (fun b => (E a ∩ E b).card)) = ∑ a ∈ I, saving a := by
    apply sum_congr rfl
    intro a ha
    dsimp only [saving]
    cases h : par a with
    | none => rfl
    | some b => exact pair a b (hpar a ha b h).2.2
  simp_rw [single] at forestBound
  rw [corr] at forestBound
  have lt : (I.biUnion E).card < (univ : Finset (↥U → Fin 3)).card := by
    simp only [card_univ, Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    omega
  obtain ⟨g,_,hg⟩ := exists_mem_notMem_of_card_lt_card lt
  let h (e : Finset (Fin m)) := if he : e ∈ U then g ⟨e,he⟩ else f e
  refine ⟨h,fun e he => dif_neg he,?_⟩
  intro S hS b
  by_contra! mono
  have hI : (S,b) ∈ I := by
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hS⟩,mem_univ _⟩,?_⟩
    intro e he hu
    simpa only [h,dif_neg hu] using mono e he
  apply hg (mem_biUnion.mpr ⟨(S,b),hI,mem_filter.mpr ⟨mem_univ _,?_⟩⟩)
  intro x hx
  simpa only [h,dif_pos x.property] using mono x.val (mem_inter.mp hx).1

theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R1_H1_R1.H2 := by
  classical
  rintro finish ⟨d,hd,cert⟩
  refine ⟨d,hd,?_⟩
  filter_upwards [cert] with k hk
  intro m force
  refine ⟨⌈d*k⌉₊,Nat.le_ceil _,?_⟩
  intro g
  by_contra! bad
  have bad' (S : Finset (Fin m)) (hS : S.card = ⌈d*k⌉₊) (b : Fin 4) :
      ∃ e ∈ S.powersetCard 3, g e ≠ b := by
    obtain ⟨e,he,hcard,hc⟩ := bad S hS b
    exact ⟨e,mem_powersetCard.mpr ⟨he,hcard⟩,hc⟩
  obtain ⟨U,f,rank,par,hpar,score⟩ := hk m g bad'
  obtain ⟨h,_,avoid⟩ := finish m k U f rank par hpar score
  obtain ⟨S,hS,b,mono⟩ := force h
  obtain ⟨e,he,ne⟩ := avoid S hS b
  exact ne (mono e (mem_powersetCard.mp he).1 (mem_powersetCard.mp he).2)

private theorem certificates_of_transfer (transfer : OMA.R_Erdos564_erdos_564_R1_H1_R1.H2) : H2 := by
  classical
  obtain ⟨d,hd,h⟩ := transfer
  refine ⟨d,hd,?_⟩
  filter_upwards [h] with k hk
  intro m g bad
  have ex : ∃ f : Finset (Fin m) → Fin 3,
      ∀ S : Finset (Fin m), S.card = k → ∀ b : Fin 3,
      ∃ e ∈ S.powersetCard 3, f e ≠ b := by
    by_contra! no
    have force (f : Finset (Fin m) → Fin 3) := no f
    obtain ⟨r,hr,mono⟩ := hk m (fun f => by
      obtain ⟨S,hS,b,hb⟩ := force f
      exact ⟨S,hS,b,fun e he hc => hb e (mem_powersetCard.mpr ⟨he,hc⟩)⟩)
    obtain ⟨T,hT,b,hb⟩ := mono g
    obtain ⟨S,hST,hS⟩ := exists_subset_card_eq
      (show ⌈d*k⌉₊ ≤ T.card by rw [hT]; exact Nat.ceil_le.mpr hr)
    obtain ⟨e,he,ne⟩ := bad S hS b
    exact ne (hb e ((mem_powersetCard.mp he).1.trans hST) (mem_powersetCard.mp he).2)
  obtain ⟨f,avoid⟩ := ex
  refine ⟨∅, f, fun _ => 0, fun _ => none, ?_⟩
  dsimp only
  have empty : (((univ : Finset (Fin m)).powersetCard k) ×ˢ (univ : Finset (Fin 3))).filter
      (fun a => ∀ e ∈ a.1.powersetCard 3, e ∉ (∅ : Finset (Finset (Fin m))) → f e = a.2) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨hm,hb⟩ := mem_filter.mp ha
    have hS := (mem_powersetCard.mp (mem_product.mp hm).1).2
    obtain ⟨e,he,hne⟩ := avoid a.1 hS a.2
    exact hne (hb e he (notMem_empty _))
  rw [empty]
  simp

/-- Certificates exist at a fixed linear scale exactly when the Ramsey transfer holds. -/
theorem transfer_iff_certificates : OMA.R_Erdos564_erdos_564_R1_H1_R1.H2 ↔ H2 :=
  ⟨certificates_of_transfer, main completion_certificate⟩

theorem triples_inter_univ (m : ℕ) (B : Finset (Fin m)) :
    B.powersetCard 3 ∩ (univ : Finset (Fin m)).powersetCard 3 =
      B.powersetCard 3 := by
  apply inter_eq_left.mpr
  intro T hT
  exact mem_powersetCard.mpr ⟨subset_univ T, (mem_powersetCard.mp hT).2⟩

theorem univ_triple_card (m : ℕ) :
    ((univ : Finset (Fin m)).powersetCard 3).card = m.choose 3 := by
  simp [card_powersetCard]

theorem triples_inter_univ_card (m k : ℕ) (B : Finset (Fin m)) (hB : B.card = k) :
    (B.powersetCard 3 ∩ (univ : Finset (Fin m)).powersetCard 3).card = k.choose 3 := by
  simp [triples_inter_univ, card_powersetCard, hB]

theorem initialScore (m k : ℕ) :
    let u := (univ : Finset (Fin m)).powersetCard 3
    let I := (univ : Finset (Fin m)).powersetCard k ×ˢ (univ : Finset (Fin 3))
    (∑ i ∈ I, 3 ^ (u.card - (i.1.powersetCard 3 ∩ u).card)) =
      m.choose k * 3 * 3 ^ (m.choose 3 - k.choose 3) := by
  dsimp only
  calc
    _ = ∑ _i ∈ ((univ : Finset (Fin m)).powersetCard k ×ˢ (univ : Finset (Fin 3))),
        3 ^ (m.choose 3 - k.choose 3) := by
      apply sum_congr rfl
      intro i hi
      have hcard := (mem_powersetCard.mp (mem_product.mp hi).1).2
      rw [univ_triple_card, triples_inter_univ_card m k i.1 hcard]
    _ = _ := by simp [card_product, card_powersetCard]

/-- For an empty initial colouring the certificate recovers the elementary
three-colour first-moment lower bound for the triple Ramsey number. -/
theorem avoiding_of_binomial (m k : ℕ) (hkm : k ≤ m)
    (hlt : m.choose k * 3 < 3^(k.choose 3)) :
    ∃ h : Finset (Fin m) → Fin 3, ∀ S : Finset (Fin m), S.card = k →
      ∀ b : Fin 3, ∃ e ∈ S.powersetCard 3, h e ≠ b := by
  classical
  let U := (univ : Finset (Fin m)).powersetCard 3
  let J := (univ : Finset (Fin m)).powersetCard k ×ˢ (univ : Finset (Fin 3))
  have all : J.filter (fun a => ∀ e ∈ a.1.powersetCard 3, e ∉ U → (0 : Fin 3) = a.2) = J := by
    apply filter_true_of_mem
    intro a _ e he hu
    exact (hu (mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp he).2⟩)).elim
  have mono := Nat.choose_le_choose 3 hkm
  have score : m.choose k * 3 * 3^(m.choose 3 - k.choose 3) < 3^(m.choose 3) := by
    calc _ < 3^(k.choose 3) * 3^(m.choose 3-k.choose 3) := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
         _ = _ := by rw [← pow_add, Nat.add_sub_of_le mono]
  have cert := completion_certificate m k U (fun _ => 0) (fun _ => 0) (fun _ => none)
  dsimp only at cert
  rw [show ((univ : Finset (Fin m)).powersetCard k ×ˢ (univ : Finset (Fin 3))).filter _ = J from all] at cert
  obtain ⟨h,_,hh⟩ := cert (by simp) (by
    have hs := initialScore m k
    dsimp only at hs
    simp only [J,U,Option.elim_none,sum_const_zero,add_zero]
    rw [hs,univ_triple_card]
    exact score)
  exact ⟨h,hh⟩

/-- With six vertices and a single unassigned triple, three compatible
four-sets describe the same completion. The forest removes two duplicate counts. -/
theorem r564_overlap_example :
    ∃ (U : Finset (Finset (Fin 6))) (f : Finset (Fin 6) → Fin 3)
      (rank : Finset (Fin 6) × Fin 3 → ℕ)
      (par : Finset (Fin 6) × Fin 3 → Option (Finset (Fin 6) × Fin 3)),
    ∃ (dec : DecidablePred (fun a : Finset (Fin 6) × Fin 3 =>
      ∀ e ∈ a.1.powersetCard 3, e ∉ U → f e = a.2)),
    let I := @Finset.filter _ _ dec
      (((univ : Finset (Fin 6)).powersetCard 4) ×ˢ (univ : Finset (Fin 3)))
    let A (a : Finset (Fin 6) × Fin 3) := a.1.powersetCard 3 ∩ U
    let w (s : Finset (Finset (Fin 6))) : ℕ := 3^(U.card-s.card)
    let saving (a : Finset (Fin 6) × Fin 3) := (par a).elim 0 (fun b => w (A a ∪ A b))
    U = {{0,1,2}} ∧ I = {({0,1,2,3},0), ({0,1,2,4},0), ({0,1,2,5},0)} ∧
    (∀ a ∈ I, ∀ b, par a = some b → b ∈ I ∧ rank b < rank a ∧ b.2 = a.2) ∧
    (∑ a ∈ I, w (A a)) = 3^U.card ∧
    (∑ a ∈ I, saving a) = 2 := by
  let base : Finset (Fin 6) := {0,1,2}
  let U : Finset (Finset (Fin 6)) := {base}
  let f (e : Finset (Fin 6)) : Fin 3 :=
    let n := (e ∩ base).card
    if 2 ≤ n then 0 else if n = 1 then 1 else 2
  let root : Finset (Fin 6) × Fin 3 := ({0,1,2,3},0)
  let rank (a : Finset (Fin 6) × Fin 3) : ℕ := if a = root then 0 else 1
  let par (a : Finset (Fin 6) × Fin 3) := if a = root then none else some root
  let dec : DecidablePred (fun a : Finset (Fin 6) × Fin 3 =>
      ∀ e ∈ a.1.powersetCard 3, e ∉ U → f e = a.2) := fun _ => inferInstance
  refine ⟨U, f, rank, par, dec, ?_⟩
  dsimp only
  refine ⟨rfl, by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  intro a ha b hb
  by_cases h : a = root
  · simp [par, h] at hb
  · have hb' : root = b := by simpa [par, h] using hb
    subst b
    refine ⟨by decide +kernel, by simp [rank, h], ?_⟩
    have hi : a ∈ ({({0,1,2,3},0), ({0,1,2,4},0), ({0,1,2,5},0)} :
        Finset (Finset (Fin 6) × Fin 3)) := by
      convert ha using 1
      decide +kernel
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> rfl

end OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R2
