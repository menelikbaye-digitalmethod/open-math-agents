import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1

/-!
# Reduction of Erdos19.erdos_19.R1.H1.R1.H2.R1.H1 (
 ≤ 12, 4 ≤ n - |b| ≤ 6)

Proves analytically:
- E19SmallOutside.color_of_small_outside_gen / _eq (Theorem A, k = |b|) / _plus1 (Theorem B, k = |b| + 1)
- E19SmallOutside.lu_offDiag_sum and E19SmallOutside.u5_color_ge6 (closing all u = 5, |b| ≥ 6,
  including (n = 11, |b| = 6) and (n = 12, |b| = 7) via the Petersen 6 1-factors pigeonhole!)
- Together with E19NearBlock.color_by_u_bound (D := 5) for (u = 4, |b| ≥ 7) (
 = 11, 12),
  reduces Erdos19.erdos_19.R1.H1.R1.H2.R1.H1 cleanly to four finite sub-goals:
  - H1: 
 ∈ {7, 8, 9};
  - H2: 
 = 10 with max block size ≤ 4 and a unique 4-block;
  - H3: 
 = 10 with max block size ≤ 6 and either ≥ 2 4-blocks or a block of size ≥ 5;
  - H4: (n = 11 ∧ |b| = 5) ∨ (n = 12 ∧ |b| = 6) (the two remaining u = 6 near-block cases).
-/

section

open Finset
open scoped Classical

namespace E19SmallOutside

set_option maxHeartbeats 800000 in
theorem color_of_small_outside_gen {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (I₀ : Finset (Finset (Fin n)))
    (_hI₀_sub : I₀ ⊆ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ a ∈ I₀, Disjoint a b)
    (hI₀_pw : ∀ a₁ ∈ I₀, ∀ a₂ ∈ I₀, a₁ ≠ a₂ → Disjoint a₁ a₂)
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k)
    (hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hnonempty : ∀ c : Fin k, ∃ A : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀), cU A = c)
    (hbk : k ≤ b.card + 1)
    (hkn : 1 + k ≤ n)
    (hFu : (Finset.univ \ b).card - 2 ≤ b.card + (Finset.univ \ b).card - 1 - k)
    (assign : Fin k → Option (Fin n))
    (hassign_mem : ∀ c x, assign c = some x →
      x ∈ b.filter (fun x => ∀ a ∈ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card), x ∉ a))
    (hassign_room : ∀ c x, assign c = some x →
      (Finset.univ.filter (fun c' : Fin k => c'.val < c.val ∧ assign c' = some x)).card + 1 ≤
        ((Finset.univ \ b) \ (((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter (fun A => cU A = c)).image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b))).card)
    (hassign_cov : ∀ x ∈ b.filter (fun x => ∀ a ∈ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card), x ∉ a),
      (Finset.univ \ b).card - (b.card + (Finset.univ \ b).card - 1 - k) ≤
        (Finset.univ.filter (fun c : Fin k => assign c = some x)).card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let LU : ∀ {m : ℕ}, Finset (Finset (Fin m)) → Finset (Fin m) → Finset (Finset (Fin m)) :=
    fun L b => (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)
  let bZero : ∀ {m : ℕ}, Finset (Finset (Fin m)) → Finset (Fin m) → Finset (Fin m) :=
    fun L b => b.filter (fun x => ∀ a ∈ LU L b, x ∉ a)
  let classOf : ∀ {m k : ℕ} {S : Finset (Finset (Fin m))}, (S → Fin k) → Fin k → Finset (Finset (Fin m)) :=
    fun {m k S} cU c => (S.attach.filter (fun A => cU A = c)).image Subtype.val
  let UcovOf : ∀ {m k : ℕ} {S : Finset (Finset (Fin m))}, Finset (Fin m) → (S → Fin k) → Fin k → Finset (Fin m) :=
    fun {m k S} b cU c => (classOf cU c).biUnion (fun a => a ∩ (Finset.univ \ b))
  let U : Finset (Fin n) := Finset.univ \ b
  let u : ℕ := U.card
  let LUset : Finset (Finset (Fin n)) := LU L b
  let LU' : Finset (Finset (Fin n)) := LUset \ I₀
  have hbu : b.card + u = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [U, u]; omega
  let F : ℕ := b.card + u - 1 - k
  have h1kF : 1 + k + F = n := by omega
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  have hG_mem : ∀ p, p ∈ G ↔ p.1 ∈ b ∧ p.2 ∈ U ∧ ({p.1, p.2} : Finset (Fin n)) ∈ L := by
    intro p; simp [G, Finset.mem_product, and_assoc]
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hne_of_bU : ∀ x ∈ b, ∀ y ∈ U, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hbu_disj hx (h ▸ hy)
  -- Classification of lines in L \ ({b} ∪ LUset) as unique pairs in G
  have hclass : ∀ a ∈ L, a ≠ b → a ∉ LUset → ∃ x ∈ b, ∃ y ∈ U, a = {x, y} := by
    intro a ha hab haLU
    have hlt2 : (a ∩ U).card ≤ 1 := by
      have : ¬ 2 ≤ (a ∩ U).card := fun h2 =>
        haLU (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, ha⟩, h2⟩)
      omega
    have hle1b : (a ∩ b).card ≤ 1 := hlin a ha b hb hab
    have hpart : (a ∩ b).card + (a ∩ U).card = a.card := by
      have hunion : (a ∩ b) ∪ (a ∩ U) = a := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases hzb : z ∈ b <;> tauto
      have hdisj : Disjoint (a ∩ b) (a ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
        Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have ha2 := hsize a ha
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : (a ∩ b).card = 1)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by omega : (a ∩ U).card = 1)
    refine ⟨x, (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2,
      y, (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2, ?_⟩
    ext z
    have hunion : z ∈ a ↔ z ∈ a ∩ b ∨ z ∈ a ∩ U := by
      simp only [Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hzb : z ∈ b <;> tauto
    rw [hunion, hx, hy]; simp
  -- Degree of x in G is at most u; and for x ∈ b \ bZero L b, at most u - 2; and for x ∈ bZero, all (x,y) ∈ G
  have hG_deg_x : ∀ x : Fin n, (G.filter (fun p => p.1 = x)).card ≤ u := by
    intro x
    calc (G.filter (fun p => p.1 = x)).card
        = ((G.filter (fun p => p.1 = x)).image Prod.snd).card := by
          rw [Finset.card_image_of_injOn]
          intro p₁ hp₁ p₂ hp₂ heq
          exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
      _ ≤ U.card := Finset.card_le_card (fun y hy => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          exact ((hG_mem p).mp (Finset.mem_filter.mp hp).1).2.1)
  have hb0_mem_G : ∀ x ∈ bZero L b, ∀ y ∈ U, (x, y) ∈ G := by
    intro x hx0 y hyU
    have hxb : x ∈ b := (Finset.mem_filter.mp hx0).1
    have hx_noLU : ∀ a ∈ LUset, x ∉ a := (Finset.mem_filter.mp hx0).2
    obtain ⟨e, heL, hxe, hye⟩ := hcov x y (hne_of_bU x hxb y hyU)
    have heb : e ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hye) hyU
    have he_nLU : e ∉ LUset := fun hLU => hx_noLU e hLU hxe
    obtain ⟨x', hx'b, y', hy'U, heq⟩ := hclass e heL heb he_nLU
    have hxx' : x = x' := by
      have : x ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hxe
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_right (hne_of_bU x hxb y' hy'U)
    have hyy' : y = y' := by
      have : y ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hye
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_left (hne_of_bU x' hx'b y hyU).symm
    exact (hG_mem (x, y)).mpr ⟨hxb, hyU, by rwa [hxx', hyy', ← heq]⟩
  have hG_deg_nonb0 : ∀ x ∈ b, x ∉ bZero L b → (G.filter (fun p => p.1 = x)).card ≤ u - 2 := by
    intro x hxb hx_not0
    have hex_a : ∃ a ∈ LUset, x ∈ a := by
      by_contra hnone; push Not at hnone
      exact hx_not0 (Finset.mem_filter.mpr ⟨hxb, hnone⟩)
    obtain ⟨a, haLU, hxa⟩ := hex_a
    have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
    have haU2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haLU).2
    have ha_card3 : 3 ≤ a.card := by
      have hx_nU : x ∉ a ∩ U := fun hxU => Finset.disjoint_left.mp hbu_disj hxb (Finset.mem_inter.mp hxU).2
      have := Finset.card_le_card (Finset.insert_subset hxa Finset.inter_subset_left : insert x (a ∩ U) ⊆ a)
      rw [Finset.card_insert_of_notMem hx_nU] at this; omega
    have hsub : (G.filter (fun p => p.1 = x)).image Prod.snd ⊆ U \ (a ∩ U) := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hpG, hpx⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hyU, hpairL⟩ := (hG_mem p).mp hpG
      refine Finset.mem_sdiff.mpr ⟨hyU, fun hyaU => ?_⟩
      have hya : p.2 ∈ a := (Finset.mem_inter.mp hyaU).1
      rw [hpx] at hpairL
      have hne : a ≠ {x, p.2} := fun h => by rw [h, Finset.card_pair (hne_of_bU x hxb p.2 hyU)] at ha_card3; omega
      have h2le : 2 ≤ (a ∩ {x, p.2}).card := by
        have hs : ({x, p.2} : Finset (Fin n)) ⊆ a ∩ {x, p.2} := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by simp [hxa, hya])
        exact (Finset.card_pair (hne_of_bU x hxb p.2 hyU)).symm ▸ Finset.card_le_card hs
      have := hlin a haL {x, p.2} hpairL hne; omega
    calc (G.filter (fun p => p.1 = x)).card
        = ((G.filter (fun p => p.1 = x)).image Prod.snd).card := by
          rw [Finset.card_image_of_injOn]
          intro p₁ hp₁ p₂ hp₂ heq
          exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
      _ ≤ (U \ (a ∩ U)).card := Finset.card_le_card hsub
      _ = u - (a ∩ U).card := Finset.card_sdiff_of_subset Finset.inter_subset_right
      _ ≤ u - 2 := Nat.sub_le_sub_left haU2 u
  -- Ty and Sy counts (same as color_of_small_outside)
  let Ty : Fin n → Finset (Finset (Fin n)) := fun y => LU'.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)
  let Sy : Fin n → Finset (Finset (Fin n)) := fun y => LU'.filter (fun a => y ∈ a ∧ Disjoint a b)
  have hTy_add_Sy : ∀ y ∈ U, (Ty y).card + (Sy y).card ≤ u - 1 := by
    intro y hyU
    have hdisj_TS : Disjoint (Ty y) (Sy y) := Finset.disjoint_left.mpr fun a h1 h2 =>
      Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    rw [← Finset.card_union_of_disjoint hdisj_TS]
    have hex_pt : ∀ a ∈ Ty y ∪ Sy y, ∃ w ∈ U.erase y, w ∈ a := by
      intro a ha
      have haLU' : a ∈ LU' ∧ y ∈ a := by
        rcases Finset.mem_union.mp ha with h | h <;> exact ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩
      have h2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU'.1).1).2
      have hy_in : y ∈ a ∩ U := Finset.mem_inter.mpr ⟨haLU'.2, hyU⟩
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy_in]; omega : 0 < ((a ∩ U).erase y).card)
      obtain ⟨hwy, hw_in⟩ := Finset.mem_erase.mp hw
      exact ⟨w, Finset.mem_erase.mpr ⟨hwy, (Finset.mem_inter.mp hw_in).2⟩, (Finset.mem_inter.mp hw_in).1⟩
    let pick : Finset (Fin n) → Fin n := fun a => if h : a ∈ Ty y ∪ Sy y then (hex_pt a h).choose else y
    have hinj : Set.InjOn pick ((Ty y ∪ Sy y : Finset _) : Set _) := by
      intro a₁ h₁ a₂ h₂ heq
      have h₁' : a₁ ∈ Ty y ∪ Sy y := Finset.mem_coe.mp h₁
      have h₂' : a₂ ∈ Ty y ∪ Sy y := Finset.mem_coe.mp h₂
      by_contra hne
      dsimp only [pick] at heq; rw [dif_pos h₁', dif_pos h₂'] at heq
      set w := (hex_pt a₁ h₁').choose
      have hw1 := (hex_pt a₁ h₁').choose_spec
      have hw2 := (hex_pt a₂ h₂').choose_spec
      have hwy : w ≠ y := (Finset.mem_erase.mp hw1.1).1
      have hy1 : y ∈ a₁ := by rcases Finset.mem_union.mp h₁' with h | h <;> exact (Finset.mem_filter.mp h).2.1
      have hy2 : y ∈ a₂ := by rcases Finset.mem_union.mp h₂' with h | h <;> exact (Finset.mem_filter.mp h).2.1
      have ha1L : a₁ ∈ L := by
        rcases Finset.mem_union.mp h₁' with h | h <;>
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1).2
      have ha2L : a₂ ∈ L := by
        rcases Finset.mem_union.mp h₂' with h | h <;>
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1).2
      have hsub : ({w, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by first | exact hw1.2 | exact hy1, by first | exact heq ▸ hw2.2 | exact hy2⟩
      have h2le : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
      have := hlin a₁ ha1L a₂ ha2L hne; omega
    calc (Ty y ∪ Sy y).card = ((Ty y ∪ Sy y).image pick).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (U.erase y).card := Finset.card_le_card (fun w hw => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
          dsimp only [pick]; rw [dif_pos ha]; exact (hex_pt a ha).choose_spec.1)
      _ = u - 1 := Finset.card_erase_of_mem hyU
  have hG_deg_y : ∀ y ∈ U, (G.filter (fun p => p.2 = y)).card + (Ty y).card = b.card := by
    intro y hyU
    let badX := b.filter (fun x => (x, y) ∉ G)
    let goodX := b.filter (fun x => (x, y) ∈ G)
    have hpart := Finset.card_filter_add_card_filter_not (s := b) (fun x => (x, y) ∈ G)
    have hgood_eq : goodX.card = (G.filter (fun p => p.2 = y)).card := by
      rw [← Finset.card_image_of_injOn (f := fun x => (x, y)) (fun _ _ _ _ h => (Prod.mk.inj h).1)]
      congr 1; ext ⟨x, y'⟩; simp only [goodX, Finset.mem_image, Finset.mem_filter, hG_mem]; constructor
      · rintro ⟨x', ⟨hx', _, _, hL⟩, hpair⟩; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact ⟨⟨hx', hyU, hL⟩, rfl⟩
      · rintro ⟨⟨hx', _, hL⟩, rfl⟩; exact ⟨x, ⟨hx', hx', hyU, hL⟩, rfl⟩
    have hbad_eq : badX.card = (Ty y).card := by
      have hex_line : ∀ x ∈ badX, ∃ a ∈ Ty y, x ∈ a := by
        intro x hx
        have hxb : x ∈ b := (Finset.mem_filter.mp hx).1
        have hnotG : (x, y) ∉ G := (Finset.mem_filter.mp hx).2
        obtain ⟨e, heL, hxe, hye⟩ := hcov x y (hne_of_bU x hxb y hyU)
        have heb : e ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hye) hyU
        have heLU : e ∈ LUset := by
          by_contra hnotLU
          obtain ⟨x', hx'b, y', hy'U, heq⟩ := hclass e heL heb hnotLU
          have hxx' : x = x' := by
            have : x ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hxe
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact this.resolve_right (hne_of_bU x hxb y' hy'U)
          have hyy' : y = y' := by
            have : y ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hye
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact this.resolve_left (hne_of_bU x' hx'b y hyU).symm
          exact hnotG ((hG_mem (x, y)).mpr ⟨hxb, hyU, by rwa [hxx', hyy', ← heq]⟩)
        have he_nI0 : e ∉ I₀ := fun hI0 => Finset.disjoint_left.mp (hI₀_disj_b e hI0) hxe hxb
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heLU, he_nI0⟩, hye, ⟨x, Finset.mem_inter.mpr ⟨hxe, hxb⟩⟩⟩, hxe⟩
      let toLine : Fin n → Finset (Fin n) := fun x => if h : x ∈ badX then (hex_line x h).choose else ∅
      apply Finset.card_bij (fun x _ => toLine x)
      · intro x hx; dsimp only [toLine]; rw [dif_pos hx]; exact (hex_line x hx).choose_spec.1
      · intro x₁ hx₁ x₂ hx₂ heq
        dsimp only [toLine] at heq; rw [dif_pos hx₁, dif_pos hx₂] at heq
        set a := (hex_line x₁ hx₁).choose
        have ha1 := (hex_line x₁ hx₁).choose_spec
        have ha2 := (hex_line x₂ hx₂).choose_spec
        have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha1.1).1).1).1).2
        have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha1.1).1).1).1).1
        by_contra hne
        have hsub : ({x₁, x₂} : Finset (Fin n)) ⊆ a ∩ b := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨ha1.2, (Finset.mem_filter.mp hx₁).1⟩
          · exact Finset.mem_inter.mpr ⟨heq ▸ ha2.2, (Finset.mem_filter.mp hx₂).1⟩
        have h2le : 2 ≤ (a ∩ b).card := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
        have := hlin a haL b hb hab; omega
      · intro a ha
        obtain ⟨haLU', hya, ⟨x, hxab⟩⟩ := Finset.mem_filter.mp ha
        obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hxab
        have hx_bad : x ∈ badX := by
          refine Finset.mem_filter.mpr ⟨hxb, fun hxG => ?_⟩
          have hpairL := ((hG_mem (x, y)).mp hxG).2.2
          have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU').1).1).2
          have ha_card : 3 ≤ a.card := by
            have h2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU').1).2
            have hx_nU : x ∉ a ∩ U := fun hxU => Finset.disjoint_left.mp hbu_disj hxb (Finset.mem_inter.mp hxU).2
            have := Finset.card_le_card (Finset.insert_subset hxa Finset.inter_subset_left : insert x (a ∩ U) ⊆ a)
            rw [Finset.card_insert_of_notMem hx_nU] at this; omega
          have hne : a ≠ {x, y} := fun h => by rw [h, Finset.card_pair (hne_of_bU x hxb y hyU)] at ha_card; omega
          have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ {x, y} := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by simp [hxa, hya])
          have h2le : 2 ≤ (a ∩ {x, y}).card := (Finset.card_pair (hne_of_bU x hxb y hyU)).symm ▸ Finset.card_le_card hsub
          have := hlin a haL {x, y} hpairL hne; omega
        refine ⟨x, hx_bad, ?_⟩
        dsimp only [toLine]; rw [dif_pos hx_bad]
        set a' := (hex_line x hx_bad).choose
        have ha'1 := (hex_line x hx_bad).choose_spec
        have ha'L : a' ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha'1.1).1).1).1).2
        have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU').1).1).2
        by_contra hne
        have hsub : ({x, y} : Finset (Fin n)) ⊆ a' ∩ a := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨ha'1.2, hxa⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha'1.1).2.1, hya⟩
        have h2le : 2 ≤ (a' ∩ a).card := (Finset.card_pair (hne_of_bU x hxb y hyU)).symm ▸ Finset.card_le_card hsub
        have := hlin a' ha'L a haL hne; omega
    change goodX.card + badX.card = b.card at hpart
    omega
  -- Color classes and Ucov / Bcov bounds (strict gap >= 1 from hnonempty!)
  let classC : Fin k → Finset (Finset (Fin n)) := classOf cU
  let Ucov : Fin k → Finset (Fin n) := UcovOf b cU
  let Bcov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ b)
  have hclass_pos : ∀ c : Fin k, 1 ≤ (classC c).card := by
    intro c; obtain ⟨A, hA⟩ := hnonempty c
    exact Finset.card_pos.mpr ⟨A.1, Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hA⟩, rfl⟩⟩
  have hBcov_le : ∀ c : Fin k, (Bcov c).card ≤ (classC c).card := by
    intro c
    calc (Bcov c).card ≤ ∑ a ∈ classC c, (a ∩ b).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ classC c, 1 := Finset.sum_le_sum fun a ha => by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
          have hmem := (Finset.mem_filter.mp (Finset.mem_sdiff.mp A.2).1).1
          exact hlin A.1 (Finset.mem_erase.mp hmem).2 b hb (Finset.mem_erase.mp hmem).1
      _ = (classC c).card := by simp
  have hUcov_ge : ∀ c : Fin k, 2 * (classC c).card ≤ (Ucov c).card := by
    intro c
    have hdisj : ((classC c) : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ U) := by
      intro a₁ h₁ a₂ h₂ hne
      obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp h₂
      have hc1 : cU A₁ = c := (Finset.mem_filter.mp hA₁).2
      have hc2 : cU A₂ = c := (Finset.mem_filter.mp hA₂).2
      have hdisjA : Disjoint A₁.1 A₂.1 := Finset.disjoint_iff_inter_eq_empty.mpr (by
        by_contra hne_int
        exact hcU_prop A₁ A₂ (fun h => hne (congrArg Subtype.val h))
          (Finset.nonempty_iff_ne_empty.mpr hne_int) (hc1.trans hc2.symm))
      exact Finset.disjoint_left.mpr fun z hz₁ hz₂ =>
        Finset.disjoint_left.mp hdisjA (Finset.mem_inter.mp hz₁).1 (Finset.mem_inter.mp hz₂).1
    dsimp only [Ucov, UcovOf]
    rw [Finset.card_biUnion hdisj]
    calc 2 * (classC c).card = ∑ _a ∈ classC c, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ classC c, (a ∩ U).card := Finset.sum_le_sum fun a ha => by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
          exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp A.2).1).2
  have hUcov_sub : ∀ c : Fin k, Ucov c ⊆ U := fun c z hz => by
    obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_inter.mp h2).2
  have hb0_not_Bcov : ∀ x ∈ bZero L b, ∀ c : Fin k, x ∉ Bcov c := by
    intro x hx0 c hxB
    obtain ⟨a, haC, hxa⟩ := Finset.mem_biUnion.mp hxB
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp haC
    exact (Finset.mem_filter.mp hx0).2 A.1 (Finset.mem_sdiff.mp A.2).1 (Finset.mem_inter.mp hxa).1
  -- Needed matchings for each y ∈ U
  let need : Fin n → ℕ := fun y => (b.card - (Ty y).card) - F
  -- Inductive extraction of pairwise edge-disjoint matchings M c ⊆ G with pre-seeding via assign
  have hex_M : ∀ j ≤ k, ∃ M : Fin k → Finset (Fin n × Fin n),
      (∀ c, M c ⊆ G) ∧
      (∀ c, j ≤ c.val → M c = ∅) ∧
      (∀ c, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ c, ∀ e ∈ M c, e.1 ∉ Bcov c ∧ e.2 ∉ Ucov c) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂)) ∧
      (∀ y ∈ U, min (need y) ((Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∉ Ucov c)).card) ≤
        (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).card) ∧
      (∀ x ∈ bZero L b, (Finset.univ.filter (fun c : Fin k => c.val < j ∧ assign c = some x)).card ≤
        (((Finset.univ.filter (fun c : Fin k => c.val < j)).biUnion M).filter (fun e => e.1 = x)).card) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ => rfl,
        fun _ _ h => (Finset.notMem_empty _ h).elim, fun _ _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ _ => Finset.disjoint_empty_left _, fun _ _ => by simp, fun _ _ => by simp⟩
    | succ j ih =>
      intro hj1
      obtain ⟨M, hMG, hMempty, hMmatch, hMavoid, hMdisj, hMneed, hMb0⟩ := ih (by omega)
      let c₀ : Fin k := ⟨j, by omega⟩
      let prevC : Finset (Fin k) := Finset.univ.filter (fun c : Fin k => c.val < j)
      let prevE : Finset (Fin n × Fin n) := prevC.biUnion M
      let matchedCnt : Fin n → ℕ := fun y =>
        (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).card
      let Need : Finset (Fin n) := (U \ Ucov c₀).filter (fun y => matchedCnt y < need y)
      -- Optional pre-seed Minit (either ∅ or {(x₀, y₀)} when assign c₀ = some x₀ needs an edge)
      have hex_seed : ∃ (Minit : Finset (Fin n × Fin n)) (W0 : Finset (Fin n)),
          Minit ⊆ G ∧ Disjoint Minit prevE ∧
          (∀ e₁ ∈ Minit, ∀ e₂ ∈ Minit, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
          (∀ e ∈ Minit, e.1 ∉ Bcov c₀ ∧ e.2 ∈ U \ Ucov c₀) ∧
          W0 ⊆ Need ∧
          (∀ y ∈ Need, y ∈ W0 ∨ ∃ x, (x, y) ∈ Minit) ∧
          (∀ e ∈ Minit, e.2 ∉ W0) ∧
          Minit.card + W0.card ≤ (U \ Ucov c₀).card ∧
          (∀ x ∈ bZero L b, assign c₀ = some x →
            (prevE.filter (fun e => e.1 = x)).card + (Minit.filter (fun e => e.1 = x)).card ≥
              (Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ assign c = some x)).card) := by
        cases hassign0 : assign c₀ with
        | none =>
          refine ⟨∅, Need, Finset.empty_subset _, Finset.disjoint_empty_left _,
            fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim,
            Finset.Subset.refl _, fun _ hy => Or.inl hy, fun _ h => (Finset.notMem_empty _ h).elim,
            by simpa using Finset.card_le_card (Finset.filter_subset _ _),
            fun x _ hx => by cases hx⟩
        | some x₀ =>
          have hx0_b0 : x₀ ∈ bZero L b := hassign_mem c₀ x₀ hassign0
          have hreq_succ : (Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ assign c = some x₀)).card =
              (Finset.univ.filter (fun c : Fin k => c.val < j ∧ assign c = some x₀)).card + 1 := by
            have hset : Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ assign c = some x₀) =
                insert c₀ (Finset.univ.filter (fun c : Fin k => c.val < j ∧ assign c = some x₀)) := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c₀]
              constructor
              · rintro ⟨hlt, ha⟩
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
                · exact Or.inr ⟨h, ha⟩
                · exact Or.inl h
              · rintro (rfl | ⟨hlt, ha⟩)
                · exact ⟨Nat.lt_succ_self _, hassign0⟩
                · exact ⟨Nat.lt_succ_of_lt hlt, ha⟩
            rw [hset, Finset.card_insert_of_notMem (by simp [c₀])]
          by_cases hdone : (Finset.univ.filter (fun c : Fin k => c.val < j ∧ assign c = some x₀)).card + 1 ≤
              (prevE.filter (fun e => e.1 = x₀)).card
          · refine ⟨∅, Need, Finset.empty_subset _, Finset.disjoint_empty_left _,
              fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim,
              Finset.Subset.refl _, fun _ hy => Or.inl hy, fun _ h => (Finset.notMem_empty _ h).elim,
              by simpa using Finset.card_le_card (Finset.filter_subset _ _), ?_⟩
            intro x _ hx
            have hxx : x = x₀ := (Option.some.inj hx).symm
            subst hxx; rw [hreq_succ]; omega
          · have hroom := hassign_room c₀ x₀ hassign0
            let usedY : Finset (Fin n) := (prevE.filter (fun e => e.1 = x₀)).image Prod.snd
            have husedY_card : usedY.card ≤ (prevE.filter (fun e => e.1 = x₀)).card := Finset.card_image_le
            have hlt_card : usedY.card < (U \ Ucov c₀).card := by
              have : (prevE.filter (fun e => e.1 = x₀)).card ≤
                  (Finset.univ.filter (fun c : Fin k => c.val < j ∧ assign c = some x₀)).card := by omega
              change (Finset.univ.filter (fun c' : Fin k => c'.val < j ∧ assign c' = some x₀)).card + 1 ≤ (U \ Ucov c₀).card at hroom
              omega
            obtain ⟨y₀, hy0_diff, hy0_nused⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
            have hy0_U : y₀ ∈ U := (Finset.mem_sdiff.mp hy0_diff).1
            have hxy0_G : (x₀, y₀) ∈ G := hb0_mem_G x₀ hx0_b0 y₀ hy0_U
            have hxy0_nprev : (x₀, y₀) ∉ prevE := fun hmem =>
              hy0_nused (Finset.mem_image.mpr ⟨(x₀, y₀), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)
            refine ⟨{(x₀, y₀)}, Need.erase y₀, Finset.singleton_subset_iff.mpr hxy0_G,
              Finset.disjoint_singleton_left.mpr hxy0_nprev,
              fun e₁ h₁ e₂ h₂ hne => (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim,
              fun e he => by rw [Finset.mem_singleton.mp he]; exact ⟨hb0_not_Bcov x₀ hx0_b0 c₀, hy0_diff⟩,
              Finset.erase_subset _ _,
              fun y hy => by
                by_cases hy0 : y = y₀
                · right; exact ⟨x₀, hy0 ▸ Finset.mem_singleton_self _⟩
                · left; exact Finset.mem_erase.mpr ⟨hy0, hy⟩,
              fun e he => by rw [Finset.mem_singleton.mp he]; exact Finset.notMem_erase _ _,
              ?_, ?_⟩
            · have hsub : insert y₀ (Need.erase y₀) ⊆ U \ Ucov c₀ :=
                Finset.insert_subset hy0_diff ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
              have hle := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem (Finset.notMem_erase _ _)] at hle
              simp only [Finset.card_singleton]; omega
            · intro x _ hx
              have hxx : x = x₀ := (Option.some.inj hx).symm
              subst hxx
              have hprev_ge := hMb0 x hx0_b0
              have hfilt : (({(x, y₀)} : Finset (Fin n × Fin n)).filter (fun e => e.1 = x)).card = 1 := by
                rw [Finset.filter_singleton, if_pos rfl, Finset.card_singleton]
              rw [hreq_succ, hfilt]; change (Finset.univ.filter (fun c : Fin k => c.val < j ∧ assign c = some x)).card ≤
                (prevE.filter (fun e => e.1 = x)).card at hprev_ge
              omega
      obtain ⟨Minit, W0, hMiG, hMiprev, hMim, hMiav, hW0sub, hNeedCov, hMi_nW0, hMiW0_le, hMi_b0⟩ := hex_seed
      -- Greedily extend Minit to cover all of W0
      have hex_M₀ : ∀ W ⊆ W0, ∃ M₀ : Finset (Fin n × Fin n),
          Minit ⊆ M₀ ∧ M₀ ⊆ G ∧ Disjoint M₀ prevE ∧
          (∀ e₁ ∈ M₀, ∀ e₂ ∈ M₀, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
          (∀ e ∈ M₀, e.1 ∉ Bcov c₀ ∧ e.2 ∈ U \ Ucov c₀ ∧ (e ∈ Minit ∨ e.2 ∈ W)) ∧
          (∀ y ∈ W, ∃ x, (x, y) ∈ M₀) ∧ M₀.card = Minit.card + W.card := by
        intro W
        induction W using Finset.induction_on with
        | empty =>
          intro _
          exact ⟨Minit, Finset.Subset.refl _, hMiG, hMiprev, hMim,
            fun e he => ⟨(hMiav e he).1, (hMiav e he).2, Or.inl he⟩,
            fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
        | @insert y W' hyW' ihW =>
          intro hWsub
          obtain ⟨M₀, hMiM₀, hM₀G, hM₀prev, hM₀m, hM₀av, hM₀cov, hM₀card⟩ :=
            ihW ((Finset.subset_insert y W').trans hWsub)
          have hyW0 : y ∈ W0 := hWsub (Finset.mem_insert_self y W')
          have hyNeed : y ∈ Need := hW0sub hyW0
          obtain ⟨hyDiff, hyLt⟩ := Finset.mem_filter.mp hyNeed
          obtain ⟨hyU, _⟩ := Finset.mem_sdiff.mp hyDiff
          let badX : Finset (Fin n) := b.filter (fun x => (x, y) ∉ G)
          let usedX : Finset (Fin n) := prevC.biUnion (fun c => ((M c).filter (fun e => e.2 = y)).image Prod.fst)
          let Forb : Finset (Fin n) := badX ∪ usedX ∪ Bcov c₀ ∪ M₀.image Prod.fst
          have hbad_card : badX.card = (Ty y).card := by
            have hpart := Finset.card_filter_add_card_filter_not (s := b) (fun x => (x, y) ∈ G)
            have hgood : (b.filter (fun x => (x, y) ∈ G)).card = (G.filter (fun p => p.2 = y)).card := by
              rw [← Finset.card_image_of_injOn (f := fun x => (x, y)) (fun _ _ _ _ h => (Prod.mk.inj h).1)]
              congr 1; ext ⟨x, y'⟩; simp only [Finset.mem_image, Finset.mem_filter, hG_mem]; constructor
              · rintro ⟨x', ⟨hx', _, _, hL⟩, hpair⟩; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact ⟨⟨hx', hyU, hL⟩, rfl⟩
              · rintro ⟨⟨hx', _, hL⟩, rfl⟩; exact ⟨x, ⟨hx', hx', hyU, hL⟩, rfl⟩
            have hdeg := hG_deg_y y hyU
            change (b.filter (fun x => (x, y) ∈ G)).card + badX.card = b.card at hpart; omega
          have hused_card : usedX.card ≤ matchedCnt y := by
            have hsub_u : usedX ⊆ (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).biUnion
                (fun c => ((M c).filter (fun e => e.2 = y)).image Prod.fst) := by
              intro x hx
              obtain ⟨c, hc, hxin⟩ := Finset.mem_biUnion.mp hx
              obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hxin
              obtain ⟨heM, hey⟩ := Finset.mem_filter.mp he
              exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2, ⟨e.1, by rwa [← hey]⟩⟩, hxin⟩
            calc usedX.card
                ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c),
                    (((M c).filter (fun e => e.2 = y)).image Prod.fst).card :=
                  (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
              _ ≤ ∑ _c ∈ Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c), 1 := by
                  refine Finset.sum_le_sum fun c _ => Finset.card_image_le.trans (Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_)
                  by_contra hne
                  exact (hMmatch c e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 hne).2
                    ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
              _ = matchedCnt y := by simp [matchedCnt]
          have hW'_le : Minit.card + W'.card + 1 ≤ (U \ Ucov c₀).card := by
            have hle := Finset.card_le_card hWsub
            rw [Finset.card_insert_of_notMem hyW'] at hle; omega
          have hUdiff : (U \ Ucov c₀).card + (Ucov c₀).card = u :=
            Finset.card_sdiff_add_card_eq_card (hUcov_sub c₀)
          have hForb_lt : Forb.card < b.card := by
            have h1 : Forb.card ≤ badX.card + usedX.card + (Bcov c₀).card + (M₀.image Prod.fst).card := by
              dsimp only [Forb]
              exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
            have h2 : (M₀.image Prod.fst).card ≤ Minit.card + W'.card :=
              Finset.card_image_le.trans (le_of_eq hM₀card)
            have h3 := hBcov_le c₀
            have h4 := hUcov_ge c₀
            have h5 := hclass_pos c₀
            have hneed_pos : 0 < need y := by omega
            have hneed_eq : need y = k - (Ty y).card - (u - 1) := by dsimp only [need, F]; omega
            omega
          obtain ⟨x, hxb, hxForb⟩ := Finset.exists_mem_notMem_of_card_lt_card hForb_lt
          have hx_not_bad : x ∉ badX := fun h => hxForb (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
          have hx_not_used : x ∉ usedX := fun h => hxForb (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
          have hx_not_Bcov : x ∉ Bcov c₀ := fun h => hxForb (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hx_not_M0 : x ∉ M₀.image Prod.fst := fun h => hxForb (Finset.mem_union_right _ h)
          have hxyG : (x, y) ∈ G := by
            by_contra hnot; exact hx_not_bad (Finset.mem_filter.mpr ⟨hxb, hnot⟩)
          have hxy_nprev : (x, y) ∉ prevE := fun hmem => by
            obtain ⟨c, hc, hxyM⟩ := Finset.mem_biUnion.mp hmem
            exact hx_not_used (Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hxyM, rfl⟩, rfl⟩⟩)
          have hxy_nM0 : (x, y) ∉ M₀ := fun h => hx_not_M0 (Finset.mem_image.mpr ⟨(x, y), h, rfl⟩)
          refine ⟨insert (x, y) M₀, hMiM₀.trans (Finset.subset_insert _ _), Finset.insert_subset hxyG hM₀G,
            Finset.disjoint_insert_left.mpr ⟨hxy_nprev, hM₀prev⟩, ?_, ?_, ?_, ?_⟩
          · intro e₁ h₁ e₂ h₂ hne
            rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂'
            · exact (hne rfl).elim
            · refine ⟨fun h => hx_not_M0 (Finset.mem_image.mpr ⟨e₂, h₂', h.symm⟩), fun h => ?_⟩
              dsimp only at h
              rcases (hM₀av e₂ h₂').2.2 with heMi | heW'
              · exact hMi_nW0 e₂ heMi (h ▸ hyW0)
              · exact hyW' (h ▸ heW')
            · refine ⟨fun h => hx_not_M0 (Finset.mem_image.mpr ⟨e₁, h₁', h⟩), fun h => ?_⟩
              dsimp only at h
              rcases (hM₀av e₁ h₁').2.2 with heMi | heW'
              · exact hMi_nW0 e₁ heMi (h.symm ▸ hyW0)
              · exact hyW' (h.symm ▸ heW')
            · exact hM₀m e₁ h₁' e₂ h₂' hne
          · intro e he
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact ⟨hx_not_Bcov, hyDiff, Or.inr (Finset.mem_insert_self y W')⟩
            · refine ⟨(hM₀av e he').1, (hM₀av e he').2.1, ?_⟩
              rcases (hM₀av e he').2.2 with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (Finset.mem_insert_of_mem h2)
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact ⟨x, Finset.mem_insert_self _ _⟩
            · obtain ⟨x', hx'⟩ := hM₀cov z hz'; exact ⟨x', Finset.mem_insert_of_mem hx'⟩
          · rw [Finset.card_insert_of_notMem hxy_nM0, Finset.card_insert_of_notMem hyW', hM₀card]; omega
      obtain ⟨M₀, hMiM₀, hM₀G, hM₀prev, hM₀m, hM₀av, hM₀cov, _⟩ := hex_M₀ W0 (Finset.Subset.refl _)
      let M' : Fin k → Finset (Fin n × Fin n) := fun c => if c = c₀ then M₀ else M c
      refine ⟨M', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [M']; split_ifs <;> [exact hM₀G; exact hMG c]
      · intro c hc; dsimp only [M']; rw [if_neg (fun h => by rw [h] at hc; dsimp only [c₀] at hc; omega)]
        exact hMempty c (by omega)
      · intro c; dsimp only [M']; split_ifs <;> [exact hM₀m; exact hMmatch c]
      · intro c e he; dsimp only [M'] at he; split_ifs at he with hc
        · subst hc; exact ⟨(hM₀av e he).1, (Finset.mem_sdiff.mp (hM₀av e he).2.1).2⟩
        · exact hMavoid c e he
      · intro c₁ c₂ hne
        dsimp only [M']
        by_cases h1 : c₁ = c₀ <;> by_cases h2 : c₂ = c₀
        · exact (hne (h1.trans h2.symm)).elim
        · rw [if_pos h1, if_neg h2]
          by_cases hc2 : c₂.val < j
          · exact Finset.disjoint_of_subset_right
              (Finset.subset_biUnion_of_mem M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩)) hM₀prev
          · rw [hMempty c₂ (by omega)]; exact Finset.disjoint_empty_right _
        · rw [if_neg h1, if_pos h2]
          by_cases hc1 : c₁.val < j
          · exact (Finset.disjoint_of_subset_right
              (Finset.subset_biUnion_of_mem M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩)) hM₀prev).symm
          · rw [hMempty c₁ (by omega)]; exact Finset.disjoint_empty_left _
        · rw [if_neg h1, if_neg h2]; exact hMdisj c₁ c₂ hne
      · intro y hyU
        have hprev := hMneed y hyU
        have havail_eq : (Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ y ∉ Ucov c)).card =
            (Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∉ Ucov c)).card +
              (if y ∉ Ucov c₀ then 1 else 0) := by
          by_cases hy0 : y ∉ Ucov c₀
          · rw [if_pos hy0]
            have hset : Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ y ∉ Ucov c) =
                insert c₀ (Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∉ Ucov c)) := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c₀]
              constructor
              · rintro ⟨hlt, hyc⟩
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
                · exact Or.inr ⟨h, hyc⟩
                · exact Or.inl h
              · rintro (rfl | ⟨hlt, hyc⟩)
                · exact ⟨Nat.lt_succ_self _, hy0⟩
                · exact ⟨Nat.lt_succ_of_lt hlt, hyc⟩
            rw [hset, Finset.card_insert_of_notMem (by simp [c₀])]
          · rw [if_neg hy0, add_zero]; congr 1; ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
            · rintro ⟨hlt, hyc⟩; refine ⟨?_, hyc⟩; by_contra hge
              exact hy0 ((Fin.ext (by dsimp only [c₀]; omega) : c = c₀) ▸ hyc)
            · rintro ⟨hlt, hyc⟩; exact ⟨Nat.lt_succ_of_lt hlt, hyc⟩
        have hmatch_eq : (Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ ∃ x, (x, y) ∈ M' c)).card =
            matchedCnt y + (if ∃ x, (x, y) ∈ M₀ then 1 else 0) := by
          by_cases hy0 : ∃ x, (x, y) ∈ M₀
          · rw [if_pos hy0]
            have hset : Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ ∃ x, (x, y) ∈ M' c) =
                insert c₀ (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)) := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c₀]
              constructor
              · rintro ⟨hlt, hx⟩
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
                · right; refine ⟨h, ?_⟩
                  have hne : c ≠ c₀ := fun hc => by rw [hc] at h; dsimp only [c₀] at h; omega
                  simpa [M', hne] using hx
                · exact Or.inl h
              · rintro (hc_eq | ⟨hlt, hx⟩)
                · have hceq : c = c₀ := Fin.ext hc_eq
                  refine ⟨by rw [hceq]; exact Nat.lt_succ_self _, ?_⟩
                  rw [hceq]; dsimp only [M']; rw [if_pos rfl]; exact hy0
                · have hne : c ≠ c₀ := fun hc => by rw [hc] at hlt; dsimp only [c₀] at hlt; omega
                  exact ⟨Nat.lt_succ_of_lt hlt, by simpa [M', hne] using hx⟩
            rw [hset, Finset.card_insert_of_notMem (by simp [c₀])]
          · rw [if_neg hy0, add_zero]; congr 1; ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
            · rintro ⟨hlt, hx⟩
              have hne : c ≠ c₀ := by rintro rfl; exact hy0 (by simpa [M'] using hx)
              have hlt' : c.val < j := by have : c.val ≠ j := fun h => hne (Fin.ext h); omega
              exact ⟨hlt', by simpa [M', hne] using hx⟩
            · rintro ⟨hlt, hx⟩
              have hne : c ≠ c₀ := fun hc => by rw [hc] at hlt; dsimp only [c₀] at hlt; omega
              exact ⟨Nat.lt_succ_of_lt hlt, by simpa [M', hne] using hx⟩
        rw [havail_eq, hmatch_eq]
        by_cases hlt : matchedCnt y < need y
        · by_cases hy0 : y ∉ Ucov c₀
          · have hyN : y ∈ Need := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyU, hy0⟩, hlt⟩
            have hcov_y : ∃ x, (x, y) ∈ M₀ := by
              rcases hNeedCov y hyN with hyW0 | ⟨x, hxMi⟩
              · exact hM₀cov y hyW0
              · exact ⟨x, hMiM₀ hxMi⟩
            rw [if_pos hy0, if_pos hcov_y]
            change min (need y) _ ≤ matchedCnt y at hprev; omega
          · rw [if_neg hy0]; change min (need y) _ ≤ matchedCnt y at hprev; omega
        · omega
      · -- bZero edge-count invariant
        intro x hx0
        have hunion_E : (Finset.univ.filter (fun c : Fin k => c.val < j + 1)).biUnion M' = M₀ ∪ prevE := by
          ext e; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, prevE, prevC]
          constructor
          · rintro ⟨c, hlt, he⟩
            by_cases hc : c = c₀
            · subst hc; left; simpa [M'] using he
            · right; have hlt' : c.val < j := by have : c.val ≠ j := fun h => hc (Fin.ext h); omega
              exact ⟨c, hlt', by simpa [M', hc] using he⟩
          · rintro (he0 | ⟨c, hlt, he⟩)
            · exact ⟨c₀, Nat.lt_succ_self _, by simpa [M'] using he0⟩
            · have hc : c ≠ c₀ := fun h => by rw [h] at hlt; dsimp only [c₀] at hlt; omega
              exact ⟨c, Nat.lt_succ_of_lt hlt, by simpa [M', hc] using he⟩
        rw [hunion_E, Finset.filter_union, Finset.card_union_of_disjoint
          (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
            (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hM₀prev))]
        by_cases has : assign c₀ = some x
        · have hge := hMi_b0 x hx0 has
          have hsub : Minit.filter (fun e => e.1 = x) ⊆ M₀.filter (fun e => e.1 = x) :=
            Finset.filter_subset_filter _ hMiM₀
          have hle := Finset.card_le_card hsub; omega
        · have hreq_eq : (Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ assign c = some x)).card =
              (Finset.univ.filter (fun c : Fin k => c.val < j ∧ assign c = some x)).card := by
            congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
            · rintro ⟨hlt, ha⟩; refine ⟨?_, ha⟩; by_contra hge
              exact has ((Fin.ext (by dsimp only [c₀]; omega) : c = c₀) ▸ ha)
            · rintro ⟨hlt, ha⟩; exact ⟨Nat.lt_succ_of_lt hlt, ha⟩
          rw [hreq_eq]; have hprev := hMb0 x hx0
          change (Finset.univ.filter (fun c : Fin k => c.val < j ∧ assign c = some x)).card ≤
            (prevE.filter (fun e => e.1 = x)).card at hprev; omega
  obtain ⟨M, hMG, _, hMmatch, hMavoid, hMdisj, hMneed, hMb0⟩ := hex_M k le_rfl
  let allM : Finset (Fin n × Fin n) := Finset.univ.biUnion M
  let G' : Finset (Fin n × Fin n) := G \ allM
  -- Bound degrees of G' on both sides by F!
  have hG'_L : ∀ x : Fin n, (G'.filter (fun e => e.1 = x)).card ≤ F := by
    intro x
    by_cases hxb : x ∈ b
    · by_cases hx0 : x ∈ bZero L b
      · have hallM_eq : (Finset.univ.filter (fun c : Fin k => c.val < k)).biUnion M = allM := by
          congr 1; ext c; simp
        have hreq_eq : (Finset.univ.filter (fun c : Fin k => c.val < k ∧ assign c = some x)).card =
            (Finset.univ.filter (fun c : Fin k => assign c = some x)).card := by
          congr 1; ext c; simp
        have hcnt := hMb0 x hx0
        rw [hallM_eq, hreq_eq] at hcnt
        have hcov_x := hassign_cov x hx0
        have hsub_G : allM.filter (fun e => e.1 = x) ⊆ G.filter (fun e => e.1 = x) := by
          intro e he
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
          obtain ⟨c, _, heM⟩ := Finset.mem_biUnion.mp h1
          exact Finset.mem_filter.mpr ⟨hMG c heM, h2⟩
        have hsdiff : G'.filter (fun e => e.1 = x) = G.filter (fun e => e.1 = x) \ allM.filter (fun e => e.1 = x) := by
          ext e; simp only [G', Finset.mem_filter, Finset.mem_sdiff]; tauto
        rw [hsdiff, Finset.card_sdiff_of_subset hsub_G]
        have hdeg := hG_deg_x x
        change u - F ≤ _ at hcov_x
        omega
      · exact ((Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans
          (hG_deg_nonb0 x hxb hx0)).trans (by dsimp only [F, u, U]; exact hFu)
    · have hempty : G'.filter (fun e => e.1 = x) = ∅ := by
        ext e; simp only [G', Finset.mem_filter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
        rintro ⟨⟨heG, _⟩, rfl⟩; exact hxb ((hG_mem e).mp heG).1
      rw [hempty]; simp
  have hG'_R : ∀ y : Fin n, (G'.filter (fun e => e.2 = y)).card ≤ F := by
    intro y
    by_cases hyU : y ∈ U
    · have havail_ge : k - ((Ty y).card + (Sy y).card) ≤
          (Finset.univ.filter (fun c : Fin k => c.val < k ∧ y ∉ Ucov c)).card := by
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k))) (fun c => y ∈ Ucov c)
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        have hcov_le : (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)).card ≤ (Ty y).card + (Sy y).card := by
          have hsub : Finset.univ.filter (fun c : Fin k => y ∈ Ucov c) ⊆
              ((Ty y ∪ Sy y).attach.image (fun A => cU ⟨A.1, by
                rcases Finset.mem_union.mp A.2 with h | h <;> exact (Finset.mem_filter.mp h).1⟩)) := by
            intro c hc
            obtain ⟨a, ha, hyaU⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hc).2
            obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
            have hyA : y ∈ A.1 := (Finset.mem_inter.mp hyaU).1
            have hATS : A.1 ∈ Ty y ∪ Sy y := by
              by_cases hhit : (A.1 ∩ b).Nonempty
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨A.2, hyA, hhit⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨A.2, hyA,
                  Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hhit)⟩)
            exact Finset.mem_image.mpr ⟨⟨A.1, hATS⟩, Finset.mem_attach _ _, (Finset.mem_filter.mp hA).2⟩
          have hdisj_TS : Disjoint (Ty y) (Sy y) := Finset.disjoint_left.mpr fun a h1 h2 =>
            Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
          calc (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)).card
              ≤ ((Ty y ∪ Sy y).attach.image _).card := Finset.card_le_card hsub
            _ ≤ (Ty y ∪ Sy y).card := Finset.card_image_le.trans (by rw [Finset.card_attach])
            _ = (Ty y).card + (Sy y).card := Finset.card_union_of_disjoint hdisj_TS
        have heq : Finset.univ.filter (fun c : Fin k => c.val < k ∧ y ∉ Ucov c) =
            Finset.univ.filter (fun c : Fin k => ¬ y ∈ Ucov c) := by ext c; simp
        rw [heq]; omega
      have hTS := hTy_add_Sy y hyU
      have hdeg_y := hG_deg_y y hyU
      have hu1 : 1 ≤ u := Finset.card_pos.mpr ⟨y, hyU⟩
      have hneed_le_avail : need y ≤ (Finset.univ.filter (fun c : Fin k => c.val < k ∧ y ∉ Ucov c)).card := by
        dsimp only [need, F]; omega
      have hmatched_ge : need y ≤ (Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ x, (x, y) ∈ M c)).card := by
        have h := hMneed y hyU; rwa [min_eq_left hneed_le_avail] at h
      have hallM_ge : need y ≤ (allM.filter (fun e => e.2 = y)).card := by
        let Cset := Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ x, (x, y) ∈ M c)
        let pickE : Fin k → Fin n × Fin n := fun c =>
          if h : c ∈ Cset then ((Finset.mem_filter.mp h).2.2.choose, y) else (y, y)
        have hinj : Set.InjOn pickE Cset := by
          intro c₁ h₁ c₂ h₂ heq
          have h₁' : c₁ ∈ Cset := Finset.mem_coe.mp h₁
          have h₂' : c₂ ∈ Cset := Finset.mem_coe.mp h₂
          by_contra hne
          dsimp only [pickE] at heq; rw [dif_pos h₁', dif_pos h₂'] at heq
          exact Finset.disjoint_left.mp (hMdisj c₁ c₂ hne)
            (Finset.mem_filter.mp h₁').2.2.choose_spec (heq ▸ (Finset.mem_filter.mp h₂').2.2.choose_spec)
        have hsub : Cset.image pickE ⊆ allM.filter (fun e => e.2 = y) := by
          intro e he; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
          dsimp only [pickE]; rw [dif_pos hc]
          exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _,
            (Finset.mem_filter.mp hc).2.2.choose_spec⟩, rfl⟩
        calc need y ≤ Cset.card := hmatched_ge
          _ = (Cset.image pickE).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (allM.filter (fun e => e.2 = y)).card := Finset.card_le_card hsub
      have hsub_G : allM.filter (fun e => e.2 = y) ⊆ G.filter (fun e => e.2 = y) := by
        intro e he; obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
        obtain ⟨c, _, heM⟩ := Finset.mem_biUnion.mp h1
        exact Finset.mem_filter.mpr ⟨hMG c heM, h2⟩
      have hsdiff : G'.filter (fun e => e.2 = y) = G.filter (fun e => e.2 = y) \ allM.filter (fun e => e.2 = y) := by
        ext e; simp only [G', Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [hsdiff, Finset.card_sdiff_of_subset hsub_G]; dsimp only [need] at hallM_ge; omega
    · have hempty : G'.filter (fun e => e.2 = y) = ∅ := by
        ext e; simp only [G', Finset.mem_filter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
        rintro ⟨⟨heG, _⟩, rfl⟩; exact hyU ((hG_mem e).mp heG).2.1
      rw [hempty]; simp
  -- König bipartite edge-coloring on G' with F colors
  obtain ⟨cG', hcG'L, hcG'R⟩ := E19NearBlock.bipartite_edge_coloring G' F hG'_L hG'_R
  have hex_pair : ∀ a ∈ L, a ≠ b → a ∉ LUset → ∃ p ∈ G, a = {p.1, p.2} := by
    intro a ha hab haLU
    obtain ⟨x, hxb, y, hyU, heq⟩ := hclass a ha hab haLU
    exact ⟨(x, y), (hG_mem (x, y)).mpr ⟨hxb, hyU, heq ▸ ha⟩, heq⟩
  let c : L → Fin n := fun A =>
    if h1 : A.1 = b ∨ A.1 ∈ I₀ then ⟨0, by omega⟩
    else if h2 : A.1 ∈ LU' then ⟨1 + (cU ⟨A.1, h2⟩).val, by have := (cU ⟨A.1, h2⟩).isLt; omega⟩
    else
      have hAb : A.1 ≠ b := fun h => h1 (Or.inl h)
      have hALU : A.1 ∉ LUset := fun h => h2 (Finset.mem_sdiff.mpr ⟨h, fun hI => h1 (Or.inr hI)⟩)
      let p := (hex_pair A.1 A.2 hAb hALU).choose
      let hpG := (hex_pair A.1 A.2 hAb hALU).choose_spec.1
      if h3 : ∃ c₀ : Fin k, p ∈ M c₀ then ⟨1 + h3.choose.val, by have := h3.choose.isLt; omega⟩
      else
        let hpG' : p ∈ G' := Finset.mem_sdiff.mpr ⟨hpG, fun hM => by
          obtain ⟨c₀, _, hpM⟩ := Finset.mem_biUnion.mp hM; exact h3 ⟨c₀, hpM⟩⟩
        ⟨1 + k + (cG' ⟨p, hpG'⟩).val, by have := (cG' ⟨p, hpG'⟩).isLt; omega⟩
  have hc_case : ∀ A : L,
      ((A.1 = b ∨ A.1 ∈ I₀) ∧ (c A).val = 0) ∨
      (∃ h2 : A.1 ∈ LU', (c A).val = 1 + (cU ⟨A.1, h2⟩).val ∧ (c A).val ≤ k) ∨
      (∃ p ∈ G, A.1 = {p.1, p.2} ∧ ∃ c₀ : Fin k, p ∈ M c₀ ∧ (c A).val = 1 + c₀.val ∧ (c A).val ≤ k) ∨
      (∃ p, ∃ hpG' : p ∈ G', A.1 = {p.1, p.2} ∧ (c A).val = 1 + k + (cG' ⟨p, hpG'⟩).val) := by
    intro A
    by_cases h1 : A.1 = b ∨ A.1 ∈ I₀
    · exact Or.inl ⟨h1, by dsimp only [c]; rw [dif_pos h1]⟩
    · by_cases h2 : A.1 ∈ LU'
      · refine Or.inr (Or.inl ⟨h2, ?_, ?_⟩)
        · dsimp only [c]; rw [dif_neg h1, dif_pos h2]
        · dsimp only [c]; rw [dif_neg h1, dif_pos h2]; dsimp only; have := (cU ⟨A.1, h2⟩).isLt; omega
      · have hAb : A.1 ≠ b := fun h => h1 (Or.inl h)
        have hALU : A.1 ∉ LUset := fun h => h2 (Finset.mem_sdiff.mpr ⟨h, fun hI => h1 (Or.inr hI)⟩)
        set p := (hex_pair A.1 A.2 hAb hALU).choose
        have hpG := (hex_pair A.1 A.2 hAb hALU).choose_spec.1
        have hpEq := (hex_pair A.1 A.2 hAb hALU).choose_spec.2
        by_cases h3 : ∃ c₀ : Fin k, p ∈ M c₀
        · refine Or.inr (Or.inr (Or.inl ⟨p, hpG, hpEq, h3.choose, h3.choose_spec, ?_, ?_⟩))
          · dsimp only [c]; rw [dif_neg h1, dif_neg h2, dif_pos h3]
          · dsimp only [c]; rw [dif_neg h1, dif_neg h2, dif_pos h3]; dsimp only; have := h3.choose.isLt; omega
        · have hpG' : p ∈ G' := Finset.mem_sdiff.mpr ⟨hpG, fun hM => by
            obtain ⟨c₀, _, hpM⟩ := Finset.mem_biUnion.mp hM; exact h3 ⟨c₀, hpM⟩⟩
          exact Or.inr (Or.inr (Or.inr ⟨p, hpG', hpEq, by dsimp only [c]; rw [dif_neg h1, dif_neg h2, dif_neg h3]⟩))
  have hLU_M_clash : ∀ (X Y : L) (hX : X.1 ∈ LU') (p : Fin n × Fin n) (hpG : p ∈ G)
      (hYeq : Y.1 = {p.1, p.2}) (c₀ : Fin k) (hpM : p ∈ M c₀),
      cU ⟨X.1, hX⟩ = c₀ → (X.1 ∩ Y.1).Nonempty → False := by
    intro X Y hX p hpG hYeq c₀ hpM hc_eq hm
    have hpav := hMavoid c₀ p hpM
    have hXclass : X.1 ∈ classC c₀ := Finset.mem_image.mpr
      ⟨⟨X.1, hX⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hc_eq⟩, rfl⟩
    obtain ⟨z, hz⟩ := hm; obtain ⟨hzX, hzY⟩ := Finset.mem_inter.mp hz
    rw [hYeq, Finset.mem_insert, Finset.mem_singleton] at hzY
    have hpMem := (hG_mem p).mp hpG
    rcases hzY with hz1 | hz2
    · exact hpav.1 (Finset.mem_biUnion.mpr ⟨X.1, hXclass, Finset.mem_inter.mpr ⟨hz1 ▸ hzX, hpMem.1⟩⟩)
    · exact hpav.2 (Finset.mem_biUnion.mpr ⟨X.1, hXclass, Finset.mem_inter.mpr ⟨hz2 ▸ hzX, hpMem.2.1⟩⟩)
  refine ⟨c, fun A B hne hmeet hcol => ?_⟩
  have hval := congrArg Fin.val hcol
  rcases hc_case A with ⟨hA1, hAv⟩ | ⟨hA2, hAv, hAle⟩ | ⟨pA, hpAG, hAeq, cA, hpAM, hAv, hAle⟩ | ⟨pA, hpAG', hAeq, hAv⟩ <;>
    rcases hc_case B with ⟨hB1, hBv⟩ | ⟨hB2, hBv, hBle⟩ | ⟨pB, hpBG, hBeq, cB, hpBM, hBv, hBle⟩ | ⟨pB, hpBG', hBeq, hBv⟩
  · rcases hA1 with hAb | hAI <;> rcases hB1 with hBb | hBI
    · exact hne (Subtype.ext (hAb.trans hBb.symm))
    · have hd := Finset.disjoint_iff_inter_eq_empty.mp (hI₀_disj_b B.1 hBI)
      rw [hAb, Finset.inter_comm, hd] at hmeet; exact Finset.not_nonempty_empty hmeet
    · have hd := Finset.disjoint_iff_inter_eq_empty.mp (hI₀_disj_b A.1 hAI)
      rw [hBb, hd] at hmeet; exact Finset.not_nonempty_empty hmeet
    · have hd := Finset.disjoint_iff_inter_eq_empty.mp (hI₀_pw A.1 hAI B.1 hBI (fun h => hne (Subtype.ext h)))
      rw [hd] at hmeet; exact Finset.not_nonempty_empty hmeet
  · omega
  · omega
  · omega
  · omega
  · exact hcU_prop ⟨A.1, hA2⟩ ⟨B.1, hB2⟩ (fun h => hne (Subtype.ext (congrArg (fun z : LU' => z.1) h))) hmeet (Fin.ext (by omega))
  · exact hLU_M_clash A B hA2 pB hpBG hBeq cB hpBM (Fin.ext (by omega)) hmeet
  · omega
  · omega
  · exact hLU_M_clash B A hB2 pA hpAG hAeq cA hpAM (Fin.ext (by omega)) (by rw [Finset.inter_comm]; exact hmeet)
  · have hc_eq : cA = cB := Fin.ext (by omega)
    have hpne : pA ≠ pB := fun h => hne (Subtype.ext (hAeq.trans (h ▸ hBeq.symm)))
    have hdisj_p := hMmatch cA pA hpAM pB (hc_eq ▸ hpBM) hpne
    obtain ⟨z, hz⟩ := hmeet; obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
    rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hzA
    rw [hBeq, Finset.mem_insert, Finset.mem_singleton] at hzB
    have hAG := (hG_mem pA).mp hpAG; have hBG := (hG_mem pB).mp hpBG
    rcases hzA with hzA | hzA <;> rcases hzB with hzB | hzB
    · exact hdisj_p.1 (hzA.symm.trans hzB)
    · exact hne_of_bU pA.1 hAG.1 pB.2 hBG.2.1 (hzA.symm.trans hzB)
    · exact hne_of_bU pB.1 hBG.1 pA.2 hAG.2.1 (hzB.symm.trans hzA)
    · exact hdisj_p.2 (hzA.symm.trans hzB)
  · omega
  · omega
  · omega
  · omega
  · have hpne : pA ≠ pB := fun h => hne (Subtype.ext (hAeq.trans (h ▸ hBeq.symm)))
    have hceq : cG' ⟨pA, hpAG'⟩ = cG' ⟨pB, hpBG'⟩ := Fin.ext (by omega)
    obtain ⟨z, hz⟩ := hmeet; obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
    rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hzA
    rw [hBeq, Finset.mem_insert, Finset.mem_singleton] at hzB
    have hAG := (hG_mem pA).mp (Finset.mem_sdiff.mp hpAG').1
    have hBG := (hG_mem pB).mp (Finset.mem_sdiff.mp hpBG').1
    rcases hzA with hzA | hzA <;> rcases hzB with hzB | hzB
    · exact hcG'L ⟨pA, hpAG'⟩ ⟨pB, hpBG'⟩ (fun he => hpne (congrArg Subtype.val he)) (hzA.symm.trans hzB) hceq
    · exact hne_of_bU pA.1 hAG.1 pB.2 hBG.2.1 (hzA.symm.trans hzB)
    · exact hne_of_bU pB.1 hBG.1 pA.2 hAG.2.1 (hzB.symm.trans hzA)
    · exact hcG'R ⟨pA, hpAG'⟩ ⟨pB, hpBG'⟩ (fun he => hpne (congrArg Subtype.val he)) (hzA.symm.trans hzB) hceq

/-- Theorem A (k = |b|, F = u - 1): no non-emptiness assumption required. -/
theorem color_of_small_outside_eq {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (I₀ : Finset (Finset (Fin n)))
    (hI₀_sub : I₀ ⊆ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ a ∈ I₀, Disjoint a b)
    (hI₀_pw : ∀ a₁ ∈ I₀, ∀ a₂ ∈ I₀, a₁ ≠ a₂ → Disjoint a₁ a₂)
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k)
    (hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hbk : k = b.card)
    (hu1 : 1 ≤ (Finset.univ \ b).card)
    (hb0 : (b.filter (fun x => ∀ a ∈ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card), x ∉ a)).card ≤
      (Finset.univ.filter (fun c : Fin k =>
        ((((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter (fun A => cU A = c)).image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b))).card < (Finset.univ \ b).card)).card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let LU : ∀ {m : ℕ}, Finset (Finset (Fin m)) → Finset (Fin m) → Finset (Finset (Fin m)) :=
    fun L b => (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)
  let bZero : ∀ {m : ℕ}, Finset (Finset (Fin m)) → Finset (Fin m) → Finset (Fin m) :=
    fun L b => b.filter (fun x => ∀ a ∈ LU L b, x ∉ a)
  let classOf : ∀ {m k : ℕ} {S : Finset (Finset (Fin m))}, (S → Fin k) → Fin k → Finset (Finset (Fin m)) :=
    fun {m k S} cU c => (S.attach.filter (fun A => cU A = c)).image Subtype.val
  let UcovOf : ∀ {m k : ℕ} {S : Finset (Finset (Fin m))}, Finset (Fin m) → (S → Fin k) → Fin k → Finset (Fin m) :=
    fun {m k S} b cU c => (classOf cU c).biUnion (fun a => a ∩ (Finset.univ \ b))
  let im : Finset (Fin k) := Finset.univ.image cU
  by_cases hsurj : ∀ c : Fin k, ∃ A : ↑(LU L b \ I₀), cU A = c
  · have hbu : b.card + (Finset.univ \ b).card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
      rw [Finset.card_univ, Fintype.card_fin] at this; omega
    let S := Finset.univ.filter (fun c : Fin k => (UcovOf b cU c).card < (Finset.univ \ b).card)
    change (bZero L b).card ≤ S.card at hb0
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hb0
    let e : { x : Fin n // x ∈ bZero L b } ≃ { c : Fin k // c ∈ T } :=
      Fintype.equivOfCardEq (by simp [Fintype.card_coe, hTcard])
    let assign : Fin k → Option (Fin n) := fun c => if h : c ∈ T then some (e.symm ⟨c, h⟩).1 else none
    refine color_of_small_outside_gen L b hb hsize hlin hcov I₀ hI₀_sub hI₀_disj_b hI₀_pw cU hcU_prop
      hsurj (by omega) (by omega) (by omega) assign ?_ ?_ ?_
    · intro c x hx; dsimp only [assign] at hx; split_ifs at hx with hc
      · exact (Option.some.inj hx) ▸ (e.symm ⟨c, hc⟩).2
    · intro c x hx
      dsimp only [assign] at hx; split_ifs at hx with hc
      have hx_eq : x = (e.symm ⟨c, hc⟩).1 := (Option.some.inj hx).symm
      have hzero : (Finset.univ.filter (fun c' : Fin k => c'.val < c.val ∧ assign c' = some x)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro c' hc'; obtain ⟨hlt, hax⟩ := (Finset.mem_filter.mp hc').2
        dsimp only [assign] at hax; split_ifs at hax with hc'T
        have hsub : e.symm ⟨c', hc'T⟩ = e.symm ⟨c, hc⟩ := Subtype.ext ((Option.some.inj hax).trans hx_eq)
        have hceq : c' = c := congrArg Subtype.val (e.symm.injective hsub)
        rw [hceq] at hlt; exact lt_irrefl _ hlt
      rw [hzero]
      have hltU : (UcovOf b cU c).card < (Finset.univ \ b).card := (Finset.mem_filter.mp (hTS hc)).2
      have hsubU : UcovOf b cU c ⊆ Finset.univ \ b := fun z hz => by
        obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_inter.mp h2).2
      rw [Finset.card_sdiff_of_subset hsubU]; omega
    · intro x hx0
      let c_x : Fin k := (e ⟨x, hx0⟩).1
      have hcx_T : c_x ∈ T := (e ⟨x, hx0⟩).2
      have hmem : c_x ∈ Finset.univ.filter (fun c : Fin k => assign c = some x) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [assign]; rw [dif_pos hcx_T]; simp [c_x]
      have h1 : 1 ≤ (Finset.univ.filter (fun c : Fin k => assign c = some x)).card :=
        Finset.card_pos.mpr ⟨c_x, hmem⟩
      omega
  · push Not at hsurj
    obtain ⟨c₀, hc₀⟩ := hsurj
    have him_lt : im.card < k := by
      have hsub : im ⊆ Finset.univ.erase c₀ := fun c hc => by
        obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hc
        exact Finset.mem_erase.mpr ⟨hc₀ A, Finset.mem_univ _⟩
      calc im.card ≤ (Finset.univ.erase c₀).card := Finset.card_le_card hsub
        _ = k - 1 := by simp [Finset.card_erase_of_mem]
        _ < k := by have := c₀.isLt; omega
    let eim : { c : Fin k // c ∈ im } ≃ Fin im.card := Fintype.equivFinOfCardEq (by simp [Fintype.card_coe])
    let cU' : ↑(LU L b \ I₀) → Fin im.card := fun A => eim ⟨cU A, Finset.mem_image_of_mem cU (Finset.mem_univ A)⟩
    refine E19NearBlock.color_of_small_outside L b hb hsize hlin hcov I₀ hI₀_sub hI₀_disj_b hI₀_pw ⟨cU', ?_⟩ (by omega)
    intro A B hne hmeet heq
    exact hcU_prop A B hne hmeet (congrArg Subtype.val (eim.injective heq))

/-- Theorem B (k = |b| + 1, F = u - 2): no non-emptiness assumption required. -/
theorem color_of_small_outside_plus1 {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (I₀ : Finset (Finset (Fin n)))
    (hI₀_sub : I₀ ⊆ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ a ∈ I₀, Disjoint a b)
    (hI₀_pw : ∀ a₁ ∈ I₀, ∀ a₂ ∈ I₀, a₁ ≠ a₂ → Disjoint a₁ a₂)
    (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k)
    (hcU_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hbk : k = b.card + 1)
    (hu2 : 2 ≤ (Finset.univ \ b).card)
    (hb0_1 : 2 * (b.filter (fun x => ∀ a ∈ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card), x ∉ a)).card ≤
      (Finset.univ.filter (fun c : Fin k =>
        ((((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter (fun A => cU A = c)).image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b))).card ≤ (Finset.univ \ b).card - 1)).card)
    (hb0_2 : (b.filter (fun x => ∀ a ∈ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card), x ∉ a)).card ≤
      (Finset.univ.filter (fun c : Fin k =>
        ((((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀).attach.filter (fun A => cU A = c)).image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b))).card ≤ (Finset.univ \ b).card - 2)).card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let LU : ∀ {m : ℕ}, Finset (Finset (Fin m)) → Finset (Fin m) → Finset (Finset (Fin m)) :=
    fun L b => (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)
  let bZero : ∀ {m : ℕ}, Finset (Finset (Fin m)) → Finset (Fin m) → Finset (Fin m) :=
    fun L b => b.filter (fun x => ∀ a ∈ LU L b, x ∉ a)
  let classOf : ∀ {m k : ℕ} {S : Finset (Finset (Fin m))}, (S → Fin k) → Fin k → Finset (Finset (Fin m)) :=
    fun {m k S} cU c => (S.attach.filter (fun A => cU A = c)).image Subtype.val
  let UcovOf : ∀ {m k : ℕ} {S : Finset (Finset (Fin m))}, Finset (Fin m) → (S → Fin k) → Fin k → Finset (Fin m) :=
    fun {m k S} b cU c => (classOf cU c).biUnion (fun a => a ∩ (Finset.univ \ b))
  let im : Finset (Fin k) := Finset.univ.image cU
  by_cases hsurj : ∀ c : Fin k, ∃ A : ↑(LU L b \ I₀), cU A = c
  · have hbu : b.card + (Finset.univ \ b).card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
      rw [Finset.card_univ, Fintype.card_fin] at this; omega
    let S1 := Finset.univ.filter (fun c : Fin k => (UcovOf b cU c).card ≤ (Finset.univ \ b).card - 1)
    let S2 := Finset.univ.filter (fun c : Fin k => (UcovOf b cU c).card ≤ (Finset.univ \ b).card - 2)
    have hS21 : S2 ⊆ S1 := fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hc).2; omega⟩
    change (bZero L b).card ≤ S2.card at hb0_2
    obtain ⟨A2, hA2S2, hA2card⟩ := Finset.exists_subset_card_eq hb0_2
    have hA2S1 : A2 ⊆ S1 := hA2S2.trans hS21
    have hdiff_ge : (bZero L b).card ≤ (S1 \ A2).card := by
      change 2 * (bZero L b).card ≤ S1.card at hb0_1
      rw [Finset.card_sdiff_of_subset hA2S1, hA2card]; omega
    obtain ⟨A1, hA1diff, hA1card⟩ := Finset.exists_subset_card_eq hdiff_ge
    have hA1S1 : A1 ⊆ S1 := hA1diff.trans Finset.sdiff_subset
    have hdisj12 : Disjoint A1 A2 := Finset.disjoint_of_subset_left hA1diff Finset.sdiff_disjoint
    let m := (bZero L b).card
    have h2m_le : 2 * m ≤ k := by
      have : (A1 ∪ A2).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_union_of_disjoint hdisj12, hA1card, hA2card, Finset.card_univ, Fintype.card_fin] at this; omega
    -- Permute Fin k so A1 -> [0, m) and A2 -> [m, 2m)
    let I1 : Finset (Fin k) := Finset.univ.filter (fun c : Fin k => c.val < m)
    let I2 : Finset (Fin k) := Finset.univ.filter (fun c : Fin k => m ≤ c.val ∧ c.val < 2 * m)
    have hI1card : I1.card = m := by
      have : I1 = (Finset.range m).attach.image (fun i => ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩) := by
        ext c; simp only [I1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]; constructor
        · intro hlt; exact ⟨⟨c.val, Finset.mem_range.mpr hlt⟩, rfl⟩
        · rintro ⟨⟨i, hi⟩, rfl⟩; exact Finset.mem_range.mp hi
      rw [this, Finset.card_image_of_injOn (fun a _ b _ h => Subtype.ext (congrArg Fin.val h)), Finset.card_attach, Finset.card_range]
    have hI2card : I2.card = m := by
      have : I2 = (Finset.range m).attach.image (fun i => ⟨m + i.1, by have := Finset.mem_range.mp i.2; omega⟩) := by
        ext c; simp only [I2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]; constructor
        · rintro ⟨h1, h2⟩; refine ⟨⟨c.val - m, Finset.mem_range.mpr (by omega)⟩, Fin.ext (by dsimp only; omega)⟩
        · rintro ⟨⟨i, hi⟩, rfl⟩; have := Finset.mem_range.mp hi; dsimp only; omega
      rw [this, Finset.card_image_of_injOn (fun a _ b _ h => Subtype.ext (by have := congrArg Fin.val h; dsimp only at this; omega)),
        Finset.card_attach, Finset.card_range]
    have hdisjI : Disjoint I1 I2 := Finset.disjoint_left.mpr fun c h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    let e1 : { c : Fin k // c ∈ A1 } ≃ { c : Fin k // c ∈ I1 } :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hA1card.trans hI1card.symm)
    let e2 : { c : Fin k // c ∈ A2 } ≃ { c : Fin k // c ∈ I2 } :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hA2card.trans hI2card.symm)
    have hRcard : (Finset.univ \ (A1 ∪ A2)).card = (Finset.univ \ (I1 ∪ I2)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_union_of_disjoint hdisj12, Finset.card_union_of_disjoint hdisjI, hA1card, hA2card, hI1card, hI2card]
    let eR : { c : Fin k // c ∈ Finset.univ \ (A1 ∪ A2) } ≃ { c : Fin k // c ∈ Finset.univ \ (I1 ∪ I2) } :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hRcard)
    let σfun : Fin k → Fin k := fun c =>
      if h1 : c ∈ A1 then (e1 ⟨c, h1⟩).1
      else if h2 : c ∈ A2 then (e2 ⟨c, h2⟩).1
      else (eR ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu => by rcases Finset.mem_union.mp hu with h | h <;> contradiction⟩⟩).1
    have hσ_inj : Function.Injective σfun := by
      intro x y hxy
      by_cases hx1 : x ∈ A1 <;> by_cases hx2 : x ∈ A2 <;> by_cases hy1 : y ∈ A1 <;> by_cases hy2 : y ∈ A2
      · exact (Finset.disjoint_left.mp hdisj12 hx1 hx2).elim
      · exact (Finset.disjoint_left.mp hdisj12 hx1 hx2).elim
      · exact (Finset.disjoint_left.mp hdisj12 hx1 hx2).elim
      · exact (Finset.disjoint_left.mp hdisj12 hx1 hx2).elim
      · exact (Finset.disjoint_left.mp hdisj12 hy1 hy2).elim
      · dsimp only [σfun] at hxy; rw [dif_pos hx1, dif_pos hy1] at hxy
        exact congrArg Subtype.val (e1.injective (Subtype.ext hxy))
      · exfalso; dsimp only [σfun] at hxy; rw [dif_pos hx1, dif_neg hy1, dif_pos hy2] at hxy
        exact Finset.disjoint_left.mp hdisjI (e1 ⟨x, hx1⟩).2 (hxy ▸ (e2 ⟨y, hy2⟩).2)
      · exfalso; dsimp only [σfun] at hxy; rw [dif_pos hx1, dif_neg hy1, dif_neg hy2] at hxy
        exact (Finset.mem_sdiff.mp (eR _).2).2 (Finset.mem_union_left _ (hxy ▸ (e1 ⟨x, hx1⟩).2))
      · exact (Finset.disjoint_left.mp hdisj12 hy1 hy2).elim
      · exfalso; dsimp only [σfun] at hxy; rw [dif_neg hx1, dif_pos hx2, dif_pos hy1] at hxy
        exact Finset.disjoint_left.mp hdisjI (e1 ⟨y, hy1⟩).2 (hxy.symm ▸ (e2 ⟨x, hx2⟩).2)
      · dsimp only [σfun] at hxy; rw [dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_pos hy2] at hxy
        exact congrArg Subtype.val (e2.injective (Subtype.ext hxy))
      · exfalso; dsimp only [σfun] at hxy; rw [dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_neg hy2] at hxy
        exact (Finset.mem_sdiff.mp (eR _).2).2 (Finset.mem_union_right _ (hxy ▸ (e2 ⟨x, hx2⟩).2))
      · exact (Finset.disjoint_left.mp hdisj12 hy1 hy2).elim
      · exfalso; dsimp only [σfun] at hxy; rw [dif_neg hx1, dif_neg hx2, dif_pos hy1] at hxy
        exact (Finset.mem_sdiff.mp (eR _).2).2 (Finset.mem_union_left _ (hxy.symm ▸ (e1 ⟨y, hy1⟩).2))
      · exfalso; dsimp only [σfun] at hxy; rw [dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_pos hy2] at hxy
        exact (Finset.mem_sdiff.mp (eR _).2).2 (Finset.mem_union_right _ (hxy.symm ▸ (e2 ⟨y, hy2⟩).2))
      · dsimp only [σfun] at hxy; rw [dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_neg hy2] at hxy
        exact congrArg Subtype.val (eR.injective (Subtype.ext hxy))
    let σ : Fin k ≃ Fin k := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
    let cU' : ↑(LU L b \ I₀) → Fin k := fun A => σ (cU A)
    have hUcov'_eq : ∀ c : Fin k, UcovOf b cU' c = UcovOf b cU (σ.symm c) := by
      intro c; dsimp only [UcovOf, classOf]; congr 1; ext a
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, cU']
      constructor
      · rintro ⟨A, hA, rfl⟩; exact ⟨A, by rw [← hA, σ.symm_apply_apply], rfl⟩
      · rintro ⟨A, hA, rfl⟩; exact ⟨A, by rw [hA, σ.apply_symm_apply], rfl⟩
    have hσsymm_I1 : ∀ c ∈ I1, σ.symm c ∈ A1 := by
      intro c hc; set a := e1.symm ⟨c, hc⟩
      have hσa : σ a.1 = c := by change σfun a.1 = c; dsimp only [σfun]; rw [dif_pos a.2]; simp [a]
      rw [← hσa, σ.symm_apply_apply]; exact a.2
    have hσsymm_I2 : ∀ c ∈ I2, σ.symm c ∈ A2 := by
      intro c hc; set a := e2.symm ⟨c, hc⟩
      have hna1 : a.1 ∉ A1 := fun h => Finset.disjoint_left.mp hdisj12 h a.2
      have hσa : σ a.1 = c := by change σfun a.1 = c; dsimp only [σfun]; rw [dif_neg hna1, dif_pos a.2]; simp [a]
      rw [← hσa, σ.symm_apply_apply]; exact a.2
    -- Map bZero bijectively onto I1 and I2
    let eb1 : { x : Fin n // x ∈ bZero L b } ≃ { c : Fin k // c ∈ I1 } :=
      Fintype.equivOfCardEq (by simp [Fintype.card_coe, hI1card, m])
    let eb2 : { x : Fin n // x ∈ bZero L b } ≃ { c : Fin k // c ∈ I2 } :=
      Fintype.equivOfCardEq (by simp [Fintype.card_coe, hI2card, m])
    let assign : Fin k → Option (Fin n) := fun c =>
      if h1 : c ∈ I1 then some (eb1.symm ⟨c, h1⟩).1
      else if h2 : c ∈ I2 then some (eb2.symm ⟨c, h2⟩).1
      else none
    refine color_of_small_outside_gen L b hb hsize hlin hcov I₀ hI₀_sub hI₀_disj_b hI₀_pw cU'
      (fun A B hne hmeet heq => hcU_prop A B hne hmeet (σ.injective heq))
      (fun c => by obtain ⟨A, hA⟩ := hsurj (σ.symm c); exact ⟨A, by simp [cU', hA]⟩)
      (by omega) (by omega) (by omega) assign ?_ ?_ ?_
    · intro c x hx; dsimp only [assign] at hx; split_ifs at hx with h1 h2
      · exact (Option.some.inj hx) ▸ (eb1.symm ⟨c, h1⟩).2
      · exact (Option.some.inj hx) ▸ (eb2.symm ⟨c, h2⟩).2
    · intro c x hx; dsimp only [assign] at hx; split_ifs at hx with h1 h2
      · have hx_eq : x = (eb1.symm ⟨c, h1⟩).1 := (Option.some.inj hx).symm
        have hzero : (Finset.univ.filter (fun c' : Fin k => c'.val < c.val ∧ assign c' = some x)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro c' hc'; obtain ⟨hlt, hax⟩ := (Finset.mem_filter.mp hc').2
          have hc'I1 : c' ∈ I1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hlt (Finset.mem_filter.mp h1).2⟩
          dsimp only [assign] at hax; rw [dif_pos hc'I1] at hax
          have hceq : c' = c := congrArg Subtype.val (eb1.symm.injective (Subtype.ext ((Option.some.inj hax).trans hx_eq)))
          rw [hceq] at hlt; exact lt_irrefl _ hlt
        change _ ≤ ((Finset.univ \ b) \ UcovOf b cU' c).card
        rw [hzero, hUcov'_eq c]
        have hle1 : (UcovOf b cU (σ.symm c)).card ≤ (Finset.univ \ b).card - 1 :=
          (Finset.mem_filter.mp (hA1S1 (hσsymm_I1 c h1))).2
        have hsubU : UcovOf b cU (σ.symm c) ⊆ Finset.univ \ b := fun z hz => by
          obtain ⟨_, _, h2'⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_inter.mp h2').2
        rw [Finset.card_sdiff_of_subset hsubU]; omega
      · have hx_eq : x = (eb2.symm ⟨c, h2⟩).1 := (Option.some.inj hx).symm
        have hle1_cnt : (Finset.univ.filter (fun c' : Fin k => c'.val < c.val ∧ assign c' = some x)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun c₁ h₁ c₂ h₂ => ?_
          obtain ⟨hlt1, hax1⟩ := (Finset.mem_filter.mp h₁).2
          obtain ⟨hlt2, hax2⟩ := (Finset.mem_filter.mp h₂).2
          have hc1_I1 : c₁ ∈ I1 := by
            dsimp only [assign] at hax1; split_ifs at hax1 with h1' h2'
            · exact h1'
            · exfalso
              have hceq : c₁ = c := congrArg Subtype.val (eb2.symm.injective (Subtype.ext ((Option.some.inj hax1).trans hx_eq)))
              rw [hceq] at hlt1; exact lt_irrefl _ hlt1
          have hc2_I1 : c₂ ∈ I1 := by
            dsimp only [assign] at hax2; split_ifs at hax2 with h1' h2'
            · exact h1'
            · exfalso
              have hceq : c₂ = c := congrArg Subtype.val (eb2.symm.injective (Subtype.ext ((Option.some.inj hax2).trans hx_eq)))
              rw [hceq] at hlt2; exact lt_irrefl _ hlt2
          dsimp only [assign] at hax1 hax2; rw [dif_pos hc1_I1] at hax1; rw [dif_pos hc2_I1] at hax2
          exact congrArg Subtype.val (eb1.symm.injective (Subtype.ext ((Option.some.inj hax1).trans (Option.some.inj hax2).symm)))
        change _ ≤ ((Finset.univ \ b) \ UcovOf b cU' c).card
        rw [hUcov'_eq c]
        have hle2 : (UcovOf b cU (σ.symm c)).card ≤ (Finset.univ \ b).card - 2 :=
          (Finset.mem_filter.mp (hA2S2 (hσsymm_I2 c h2))).2
        have hsubU : UcovOf b cU (σ.symm c) ⊆ Finset.univ \ b := fun z hz => by
          obtain ⟨_, _, h2'⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_inter.mp h2').2
        rw [Finset.card_sdiff_of_subset hsubU]; omega
    · intro x hx0
      let c1 : Fin k := (eb1 ⟨x, hx0⟩).1
      let c2 : Fin k := (eb2 ⟨x, hx0⟩).1
      have hc1_I1 : c1 ∈ I1 := (eb1 ⟨x, hx0⟩).2
      have hc2_I2 : c2 ∈ I2 := (eb2 ⟨x, hx0⟩).2
      have hc12 : c1 ≠ c2 := fun h => Finset.disjoint_left.mp hdisjI hc1_I1 (h ▸ hc2_I2)
      have hc2_nI1 : c2 ∉ I1 := fun h => Finset.disjoint_left.mp hdisjI h hc2_I2
      have hsub : ({c1, c2} : Finset (Fin k)) ⊆ Finset.univ.filter (fun c : Fin k => assign c = some x) := by
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hc with rfl | rfl
        · dsimp only [assign]; rw [dif_pos hc1_I1]; simp [c1]
        · dsimp only [assign]; rw [dif_neg hc2_nI1, dif_pos hc2_I2]; simp [c2]
      have h2le : 2 ≤ (Finset.univ.filter (fun c : Fin k => assign c = some x)).card :=
        (Finset.card_pair hc12).symm ▸ Finset.card_le_card hsub
      omega
  · push Not at hsurj
    obtain ⟨c₀, hc₀⟩ := hsurj
    have him_lt : im.card < k := by
      have hsub : im ⊆ Finset.univ.erase c₀ := fun c hc => by
        obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hc
        exact Finset.mem_erase.mpr ⟨hc₀ A, Finset.mem_univ _⟩
      calc im.card ≤ (Finset.univ.erase c₀).card := Finset.card_le_card hsub
        _ = k - 1 := by simp [Finset.card_erase_of_mem]
        _ < k := by have := c₀.isLt; omega
    let eim : { c : Fin k // c ∈ im } ≃ Fin im.card := Fintype.equivFinOfCardEq (by simp [Fintype.card_coe])
    let cU' : ↑(LU L b \ I₀) → Fin im.card := fun A => eim ⟨cU A, Finset.mem_image_of_mem cU (Finset.mem_univ A)⟩
    have hcU'_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU' A ≠ cU' B := fun A B hne hmeet heq =>
      hcU_prop A B hne hmeet (congrArg Subtype.val (eim.injective heq))
    by_cases hlt_b : im.card < b.card
    · exact E19NearBlock.color_of_small_outside L b hb hsize hlin hcov I₀ hI₀_sub hI₀_disj_b hI₀_pw ⟨cU', hcU'_prop⟩ (by omega)
    · have him_eq : im.card = b.card := by omega
      have hUcov'_eq : ∀ c : Fin im.card, UcovOf b cU' c = UcovOf b cU (eim.symm c).1 := by
        intro c; dsimp only [UcovOf, classOf]; congr 1; ext a
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, cU']
        constructor
        · rintro ⟨A, hA, rfl⟩; exact ⟨A, by have := congrArg (fun z => (eim.symm z).1) hA; simpa using this, rfl⟩
        · rintro ⟨A, hA, rfl⟩
          refine ⟨A, ?_, rfl⟩
          apply eim.symm.injective; apply Subtype.ext; simpa using hA
      have hb0_le : (bZero L b).card ≤ (Finset.univ.filter (fun c : Fin im.card => (UcovOf b cU' c).card < (Finset.univ \ b).card)).card := by
        let S1 := Finset.univ.filter (fun c : Fin k => (UcovOf b cU c).card ≤ (Finset.univ \ b).card - 1)
        have hS1_sub : S1 \ {c₀} ⊆ (Finset.univ.filter (fun c : Fin im.card => (UcovOf b cU' c).card < (Finset.univ \ b).card)).image (fun c => (eim.symm c).1) := by
          intro c hc
          obtain ⟨hcS1, hne0⟩ := Finset.mem_sdiff.mp hc
          have hne0' : c ≠ c₀ := Finset.notMem_singleton.mp hne0
          have hc_im : c ∈ im := by
            have hsub_er : im ⊆ Finset.univ.erase c₀ := fun x hx => by
              obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_erase.mpr ⟨hc₀ A, Finset.mem_univ _⟩
            have heq_er : im = Finset.univ.erase c₀ := Finset.eq_of_subset_of_card_le hsub_er (by simp [him_eq, hbk])
            rw [heq_er]; exact Finset.mem_erase.mpr ⟨hne0', Finset.mem_univ _⟩
          refine Finset.mem_image.mpr ⟨eim ⟨c, hc_im⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          rw [hUcov'_eq]; simp only [Equiv.symm_apply_apply]
          have := (Finset.mem_filter.mp hcS1).2; omega
        have hle := Finset.card_le_card hS1_sub
        have h1 : S1.card - 1 ≤ (S1 \ {c₀}).card := by
          have h2 := Finset.le_card_sdiff {c₀} S1; simp at h2; omega
        have h3 := Finset.card_image_le (f := fun c : Fin im.card => (eim.symm c).1)
          (s := Finset.univ.filter (fun c : Fin im.card => (UcovOf b cU' c).card < (Finset.univ \ b).card))
        change 2 * (bZero L b).card ≤ S1.card at hb0_1
        omega
      exact color_of_small_outside_eq L b hb hsize hlin hcov I₀ hI₀_sub hI₀_disj_b hI₀_pw cU' hcU'_prop him_eq (by omega) hb0_le

/- ## Section 2: Structure of `LU` and General Partition/Matching Coloring Helpers -/
theorem lu_offDiag_sum {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    ∑ a ∈ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card),
      (a ∩ (Finset.univ \ b)).card * ((a ∩ (Finset.univ \ b)).card - 1) =
    (Finset.univ \ b).card * ((Finset.univ \ b).card - 1) := by
  let LU := fun (L : Finset (Finset (Fin n))) (b : Finset (Fin n)) =>
    (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)
  let U := Finset.univ \ b
  have hoff : ∀ s : Finset (Fin n), s.offDiag.card = s.card * (s.card - 1) := fun s => by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hdisj : (LU L b : Set (Finset (Fin n))).PairwiseDisjoint (fun a => (a ∩ U).offDiag) := by
    intro a₁ h₁ a₂ h₂ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    obtain ⟨h1a, h1b, h1ne⟩ := Finset.mem_offDiag.mp hp₁
    obtain ⟨h2a, h2b, _⟩ := Finset.mem_offDiag.mp hp₂
    have ha1L : a₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp h₁).1).2
    have ha2L : a₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp h₂).1).2
    have hsub : ({p.1, p.2} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1a).1, (Finset.mem_inter.mp h2a).1⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1b).1, (Finset.mem_inter.mp h2b).1⟩
    have h2le : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair h1ne).symm ▸ Finset.card_le_card hsub
    have := hlin a₁ ha1L a₂ ha2L hne; omega
  have hunion : (LU L b).biUnion (fun a => (a ∩ U).offDiag) = U.offDiag := by
    ext ⟨x, y⟩; simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_inter]; constructor
    · rintro ⟨_, _, ⟨_, hxU⟩, ⟨_, hyU⟩, hxy⟩; exact ⟨hxU, hyU, hxy⟩
    · rintro ⟨hxU, hyU, hxy⟩
      obtain ⟨e, heL, hxe, hye⟩ := hcov x y hxy
      have heb : e ≠ b := fun h => (Finset.mem_sdiff.mp hxU).2 (h ▸ hxe)
      have h2 : 2 ≤ (e ∩ U).card := by
        have hsub : ({x, y} : Finset (Fin n)) ⊆ e ∩ U := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
        exact (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heb, heL⟩, h2⟩, ⟨hxe, hxU⟩, ⟨hye, hyU⟩, hxy⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_biUnion hdisj] at hcard
  simpa only [hoff] using hcard
theorem not_both_clash {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {a e₁ e₂ : Finset (Fin n)}
    (ha : a ∈ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card))
    (he₁ : e₁ ∈ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card))
    (he₂ : e₂ ∈ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card))
    (hne : e₁ ≠ e₂)
    (hd₁ : Disjoint (a ∩ (Finset.univ \ b)) (e₁ ∩ (Finset.univ \ b)))
    (hd₂ : Disjoint (a ∩ (Finset.univ \ b)) (e₂ ∩ (Finset.univ \ b)))
    (hmeetU : ((e₁ ∩ e₂) ∩ (Finset.univ \ b)).Nonempty) :
    Disjoint a e₁ ∨ Disjoint a e₂ := by
  by_contra hboth; push Not at hboth
  obtain ⟨h1, h2⟩ := hboth
  obtain ⟨x₁, hx1⟩ := Finset.not_disjoint_iff_nonempty_inter.mp h1
  obtain ⟨x₂, hx2⟩ := Finset.not_disjoint_iff_nonempty_inter.mp h2
  obtain ⟨hx1a, hx1e1⟩ := Finset.mem_inter.mp hx1
  obtain ⟨hx2a, hx2e2⟩ := Finset.mem_inter.mp hx2
  have hx1b : x₁ ∈ b := by
    by_contra hn
    have hU : x₁ ∈ Finset.univ \ b := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩
    exact Finset.disjoint_left.mp hd₁ (Finset.mem_inter.mpr ⟨hx1a, hU⟩) (Finset.mem_inter.mpr ⟨hx1e1, hU⟩)
  have hx2b : x₂ ∈ b := by
    by_contra hn
    have hU : x₂ ∈ Finset.univ \ b := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩
    exact Finset.disjoint_left.mp hd₂ (Finset.mem_inter.mpr ⟨hx2a, hU⟩) (Finset.mem_inter.mpr ⟨hx2e2, hU⟩)
  have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2
  have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).1
  have hx12 : x₁ = x₂ := Finset.card_le_one.mp (hlin a haL b hb hab) x₁ (Finset.mem_inter.mpr ⟨hx1a, hx1b⟩)
    x₂ (Finset.mem_inter.mpr ⟨hx2a, hx2b⟩)
  subst hx12
  obtain ⟨y, hy⟩ := hmeetU
  obtain ⟨hye12, hyU⟩ := Finset.mem_inter.mp hy
  have hxy : x₁ ≠ y := fun h => (Finset.mem_sdiff.mp hyU).2 (h ▸ hx1b)
  have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp he₁).1).2
  have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp he₂).1).2
  have hsub : ({x₁, y} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hx1e1, hx2e2⟩
    · exact hye12
  have h2le : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
  have := hlin e₁ he1L e₂ he2L hne; omega
theorem exists_coloring_of_classes {n : ℕ} (b : Finset (Fin n)) (S : Finset (Finset (Fin n)))
    (classes : Finset (Finset (Finset (Fin n))))
    (hcov : ∀ a ∈ S, ∃ C ∈ classes, a ∈ C)
    (hproper : ∀ C ∈ classes, ∀ a₁ ∈ C, ∀ a₂ ∈ C, a₁ ≠ a₂ → Disjoint a₁ a₂) :
    ∃ cU : S → Fin classes.card,
      (∀ A B : S, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B) ∧
      (∀ t : ℕ, (classes.filter (fun C => (C.biUnion (fun a => a ∩ (Finset.univ \ b))).card ≤ t)).card ≤
        (Finset.univ.filter (fun c : Fin classes.card =>
          (((S.attach.filter (fun A => cU A = c)).image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b))).card ≤ t)).card) := by
  let LU : ∀ {m : ℕ}, Finset (Finset (Fin m)) → Finset (Fin m) → Finset (Finset (Fin m)) :=
    fun L b => (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)
  let bZero : ∀ {m : ℕ}, Finset (Finset (Fin m)) → Finset (Fin m) → Finset (Fin m) :=
    fun L b => b.filter (fun x => ∀ a ∈ LU L b, x ∉ a)
  let classOf : ∀ {m k : ℕ} {S : Finset (Finset (Fin m))}, (S → Fin k) → Fin k → Finset (Finset (Fin m)) :=
    fun {m k S} cU c => (S.attach.filter (fun A => cU A = c)).image Subtype.val
  let UcovOf : ∀ {m k : ℕ} {S : Finset (Finset (Fin m))}, Finset (Fin m) → (S → Fin k) → Fin k → Finset (Fin m) :=
    fun {m k S} b cU c => (classOf cU c).biUnion (fun a => a ∩ (Finset.univ \ b))
  let e : { C : Finset (Finset (Fin n)) // C ∈ classes } ≃ Fin classes.card :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_coe])
  let cU : S → Fin classes.card := fun A => e ⟨(hcov A.1 A.2).choose, (hcov A.1 A.2).choose_spec.1⟩
  refine ⟨cU, ?_, ?_⟩
  · intro A B hne hmeet heq
    have hCeq : (hcov A.1 A.2).choose = (hcov B.1 B.2).choose := congrArg Subtype.val (e.injective heq)
    have hA_in : A.1 ∈ (hcov A.1 A.2).choose := (hcov A.1 A.2).choose_spec.2
    have hB_in : B.1 ∈ (hcov A.1 A.2).choose := hCeq ▸ (hcov B.1 B.2).choose_spec.2
    have hdisj := hproper _ (hcov A.1 A.2).choose_spec.1 A.1 hA_in B.1 hB_in (fun h => hne (Subtype.ext h))
    exact (Finset.not_disjoint_iff_nonempty_inter.mpr hmeet) hdisj
  · intro t
    let goodC := classes.filter (fun C => (C.biUnion (fun a => a ∩ (Finset.univ \ b))).card ≤ t)
    let f : { C // C ∈ goodC } → Fin classes.card := fun C => e ⟨C.1, (Finset.mem_filter.mp C.2).1⟩
    have hf_inj : Function.Injective f := fun x y hxy => by
      dsimp only [f] at hxy
      exact Subtype.ext (congrArg (Subtype.val : { C // C ∈ classes } → _) (e.injective hxy))
    have hsub : (Finset.univ : Finset { C // C ∈ goodC }).image f ⊆
        Finset.univ.filter (fun c : Fin classes.card => (UcovOf b cU c).card ≤ t) := by
      intro c hc
      obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hUsub : UcovOf b cU (f C) ⊆ C.1.biUnion (fun a => a ∩ (Finset.univ \ b)) := by
        intro z hz
        obtain ⟨a, haClass, hza⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp haClass
        have hAeq : cU A = f C := (Finset.mem_filter.mp hA).2
        have hCeq : (hcov A.1 A.2).choose = C.1 := congrArg Subtype.val (e.injective hAeq)
        exact Finset.mem_biUnion.mpr ⟨A.1, hCeq ▸ (hcov A.1 A.2).choose_spec.2, hza⟩
      exact (Finset.card_le_card hUsub).trans (Finset.mem_filter.mp C.2).2
    calc goodC.card = Fintype.card { C // C ∈ goodC } := (Fintype.card_coe goodC).symm
      _ = ((Finset.univ : Finset { C // C ∈ goodC }).image f).card := by
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
      _ ≤ (Finset.univ.filter (fun c : Fin classes.card => (UcovOf b cU c).card ≤ t)).card :=
          Finset.card_le_card hsub
theorem exists_coloring_of_pairs {n : ℕ} (b : Finset (Fin n)) (S : Finset (Finset (Fin n)))
    (pairs : Finset (Finset (Finset (Fin n))))
    (hp_card : ∀ P ∈ pairs, P.card = 2)
    (hp_sub : ∀ P ∈ pairs, P ⊆ S)
    (hp_disj : ∀ P ∈ pairs, ∀ a₁ ∈ P, ∀ a₂ ∈ P, a₁ ≠ a₂ → Disjoint a₁ a₂)
    (hp_pw : ∀ P₁ ∈ pairs, ∀ P₂ ∈ pairs, P₁ ≠ P₂ → Disjoint P₁ P₂) :
    ∃ (k : ℕ) (cU : S → Fin k),
      k = S.card - pairs.card ∧
      (∀ A B : S, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B) ∧
      (∀ t : ℕ,
        (pairs.filter (fun P => (P.biUnion (fun a => a ∩ (Finset.univ \ b))).card ≤ t)).card +
        ((S \ pairs.biUnion id).filter (fun a => (a ∩ (Finset.univ \ b)).card ≤ t)).card ≤
          (Finset.univ.filter (fun c : Fin k =>
            (((S.attach.filter (fun A => cU A = c)).image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b))).card ≤ t)).card) := by
  let LU : ∀ {m : ℕ}, Finset (Finset (Fin m)) → Finset (Fin m) → Finset (Finset (Fin m)) :=
    fun L b => (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)
  let bZero : ∀ {m : ℕ}, Finset (Finset (Fin m)) → Finset (Fin m) → Finset (Fin m) :=
    fun L b => b.filter (fun x => ∀ a ∈ LU L b, x ∉ a)
  let classOf : ∀ {m k : ℕ} {S : Finset (Finset (Fin m))}, (S → Fin k) → Fin k → Finset (Finset (Fin m)) :=
    fun {m k S} cU c => (S.attach.filter (fun A => cU A = c)).image Subtype.val
  let UcovOf : ∀ {m k : ℕ} {S : Finset (Finset (Fin m))}, Finset (Fin m) → (S → Fin k) → Fin k → Finset (Fin m) :=
    fun {m k S} b cU c => (classOf cU c).biUnion (fun a => a ∩ (Finset.univ \ b))
  let U := Finset.univ \ b
  let used := pairs.biUnion id
  have hused_sub : used ⊆ S := by
    intro a ha; obtain ⟨P, hP, haP⟩ := Finset.mem_biUnion.mp ha; exact hp_sub P hP haP
  have hused_card : used.card = 2 * pairs.card := by
    dsimp only [used]
    rw [Finset.card_biUnion (t := id) (fun P₁ h₁ P₂ h₂ hne => hp_pw P₁ h₁ P₂ h₂ hne)]
    simp only [id_eq]
    rw [Finset.sum_congr rfl (fun P hP => hp_card P hP), Finset.sum_const, smul_eq_mul, mul_comm]
  let R := S \ used
  have hR_card : R.card = S.card - 2 * pairs.card := by
    rw [Finset.card_sdiff_of_subset hused_sub, hused_card]
  have h2le : 2 * pairs.card ≤ S.card := hused_card ▸ Finset.card_le_card hused_sub
  let sing : Finset (Finset (Finset (Fin n))) := R.image (fun a => {a})
  have hdisj_ps : Disjoint pairs sing := Finset.disjoint_left.mpr fun P hP hS => by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hS
    have := hp_card _ hP; simp at this
  let classes := pairs ∪ sing
  have hclasses_card : classes.card = S.card - pairs.card := by
    rw [Finset.card_union_of_disjoint hdisj_ps,
      Finset.card_image_of_injective _ Finset.singleton_injective, hR_card]; omega
  obtain ⟨cU, hc_prop, hc_cnt⟩ := exists_coloring_of_classes b S classes
    (fun a ha => by
      by_cases hu : a ∈ used
      · obtain ⟨P, hP, haP⟩ := Finset.mem_biUnion.mp hu
        exact ⟨P, Finset.mem_union_left _ hP, haP⟩
      · exact ⟨{a}, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨ha, hu⟩)),
          Finset.mem_singleton_self a⟩)
    (fun C hC a₁ h₁ a₂ h₂ hne => by
      rcases Finset.mem_union.mp hC with hP | hS
      · exact hp_disj C hP a₁ h₁ a₂ h₂ hne
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hS
        exact (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim)
  refine ⟨classes.card, cU, hclasses_card, hc_prop, fun t => ?_⟩
  have h1 := hc_cnt t
  have hfilt : classes.filter (fun C => (C.biUnion (fun a => a ∩ U)).card ≤ t) =
      pairs.filter (fun P => (P.biUnion (fun a => a ∩ U)).card ≤ t) ∪
      sing.filter (fun C => (C.biUnion (fun a => a ∩ U)).card ≤ t) := Finset.filter_union _ _ _
  have hsing_eq : (sing.filter (fun C => (C.biUnion (fun a => a ∩ U)).card ≤ t)).card =
      (R.filter (fun a => (a ∩ U).card ≤ t)).card := by
    have : sing.filter (fun C => (C.biUnion (fun a => a ∩ U)).card ≤ t) =
        (R.filter (fun a => (a ∩ U).card ≤ t)).image (fun a => {a}) := by
      ext C; simp only [sing, Finset.mem_filter, Finset.mem_image]; constructor
      · rintro ⟨⟨a, haR, rfl⟩, hle⟩; exact ⟨a, ⟨haR, by simpa using hle⟩, rfl⟩
      · rintro ⟨a, ⟨haR, hle⟩, rfl⟩; exact ⟨⟨a, haR, rfl⟩, by simpa using hle⟩
    rw [this, Finset.card_image_of_injective _ Finset.singleton_injective]
  have hdisj_f : Disjoint (pairs.filter (fun P => (P.biUnion (fun a => a ∩ U)).card ≤ t))
      (sing.filter (fun C => (C.biUnion (fun a => a ∩ U)).card ≤ t)) :=
    Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj_ps)
  rw [hfilt, Finset.card_union_of_disjoint hdisj_f, hsing_eq] at h1
  exact h1

/- ## Section 3: Pure Analytic Closure for `u = 4` (`|b| = 6`) and `u = 5` (`|b| ≥ 5`) -/

private theorem exists_petersen_1factors :
    ∃ (petF : Fin 6 → List ((Fin 5 × Fin 5) × (Fin 5 × Fin 5)))
      (petEdges : List ((Fin 5 × Fin 5) × (Fin 5 × Fin 5))),
      (∀ k : Fin 6, (petF k).length = 5 ∧ (petF k).Nodup ∧
        (∀ p ∈ petF k, p ∈ petEdges ∧ p.1.1 < p.1.2 ∧ p.2.1 < p.2.2 ∧
          p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2) ∧
        (∀ p ∈ petF k, ∀ q ∈ petF k, p ≠ q →
          p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)) ∧
      (∀ p ∈ petEdges, p.1.1 < p.1.2 ∧ p.2.1 < p.2.2 ∧ p.1.1 < p.2.1 ∧ p.1 ≠ p.2 ∧
        p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2) ∧
      (∀ p ∈ petEdges, ((Finset.univ : Finset (Fin 6)).filter (fun k => p ∈ petF k)).card = 2) := by
  let petF : Fin 6 → List ((Fin 5 × Fin 5) × (Fin 5 × Fin 5)) := fun k =>
    match k.val with
    | 0 => [((0,1),(2,3)), ((0,2),(1,4)), ((0,3),(2,4)), ((0,4),(1,3)), ((1,2),(3,4))]
    | 1 => [((0,1),(2,3)), ((0,2),(3,4)), ((0,3),(1,4)), ((0,4),(1,2)), ((1,3),(2,4))]
    | 2 => [((0,1),(2,4)), ((0,2),(1,3)), ((0,3),(1,4)), ((0,4),(2,3)), ((1,2),(3,4))]
    | 3 => [((0,1),(2,4)), ((0,2),(3,4)), ((0,3),(1,2)), ((0,4),(1,3)), ((1,4),(2,3))]
    | 4 => [((0,1),(3,4)), ((0,2),(1,3)), ((0,3),(2,4)), ((0,4),(1,2)), ((1,4),(2,3))]
    | _ => [((0,1),(3,4)), ((0,2),(1,4)), ((0,3),(1,2)), ((0,4),(2,3)), ((1,3),(2,4))]
  let petEdges : List ((Fin 5 × Fin 5) × (Fin 5 × Fin 5)) :=
    [((0,1),(2,3)), ((0,1),(2,4)), ((0,1),(3,4)),
     ((0,2),(1,3)), ((0,2),(1,4)), ((0,2),(3,4)),
     ((0,3),(1,2)), ((0,3),(1,4)), ((0,3),(2,4)),
     ((0,4),(1,2)), ((0,4),(1,3)), ((0,4),(2,3)),
     ((1,2),(3,4)), ((1,3),(2,4)), ((1,4),(2,3))]
  refine ⟨petF, petEdges, ?_, ?_, ?_⟩
  · have h1 : (List.finRange 6).all (fun k => (petF k).length == 5) = true := by decide
    have h2 : (List.finRange 6).all (fun k =>
        (petF k).all (fun p => petEdges.contains p && decide (p.1.1 < p.1.2) && decide (p.2.1 < p.2.2) &&
          (p.1.1 != p.2.1) && (p.1.1 != p.2.2) && (p.1.2 != p.2.1) && (p.1.2 != p.2.2))) = true := by decide
    have h3 : (List.finRange 6).all (fun k =>
        (petF k).all (fun p => (petF k).all (fun q =>
          (p == q) || ((p.1 != q.1) && (p.1 != q.2) && (p.2 != q.1) && (p.2 != q.2))))) = true := by decide
    have hnod : ∀ k : Fin 6, (petF k).Nodup := by
      intro k; fin_cases k <;> simp [petF]
    intro k
    refine ⟨beq_iff_eq.mp (List.all_eq_true.mp h1 k (List.mem_finRange k)), hnod k, ?_, ?_⟩
    · intro p hp
      have := List.all_eq_true.mp (List.all_eq_true.mp h2 k (List.mem_finRange k)) p hp
      simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq, bne_iff_ne] at this
      exact ⟨this.1.1.1.1.1.1, this.1.1.1.1.1.2, this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
    · intro p hp q hq hne
      have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h3 k (List.mem_finRange k)) p hp) q hq
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne] at this
      have h4 := this.resolve_left hne
      exact ⟨h4.1.1.1, h4.1.1.2, h4.1.2, h4.2⟩
  · have h : petEdges.all (fun p =>
        decide (p.1.1 < p.1.2) && decide (p.2.1 < p.2.2) && decide (p.1.1 < p.2.1) && (p.1 != p.2) &&
        (p.1.1 != p.2.1) && (p.1.1 != p.2.2) && (p.1.2 != p.2.1) && (p.1.2 != p.2.2)) = true := by decide
    intro p hp
    have := List.all_eq_true.mp h p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at this
    exact ⟨this.1.1.1.1.1.1.1, this.1.1.1.1.1.1.2, this.1.1.1.1.1.2, this.1.1.1.1.2,
      this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  · have hcheck : petEdges.all (fun p => ((List.finRange 6).countP (fun k => (petF k).contains p)) == 2) = true := by
      decide
    intro p hp
    have hm := beq_iff_eq.mp (List.all_eq_true.mp hcheck p hp)
    rw [← hm, List.countP_eq_length_filter]
    have hset : (Finset.univ : Finset (Fin 6)).filter (fun k => p ∈ petF k) =
        ((List.finRange 6).filter (fun k => (petF k).contains p)).toFinset := by
      ext k; simp
    rw [hset, List.toFinset_card_of_nodup ((List.nodup_finRange 6).filter _)]

private lemma mem_fin5_pairs (i j : Fin 5) (h : i < j) :
    (i, j) ∈ ([(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)] : List (Fin 5 × Fin 5)) := by
  fin_cases i <;> fin_cases j <;> simp_all

set_option maxHeartbeats 1200000 in
private theorem u5_chi_le_6_K5 {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu5 : (Finset.univ \ b).card = 5)
    (hcard10 : ((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)).card = 10)
    (hall2 : ∀ a ∈ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card), (a ∩ (Finset.univ \ b)).card = 2) :
    ∃ (k : ℕ) (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ ∅) → Fin k),
      k ≤ 6 ∧
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B) ∧
      (k = 1 ∨ ∀ c : Fin k, ((((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ ∅).attach.filter (fun A => cU A = c)).image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b))).card ≤ 4) ∧
      (k ≤ 5 ∨ 2 ≤ (Finset.univ.filter (fun c : Fin k => ((((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ ∅).attach.filter (fun A => cU A = c)).image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b))).card ≤ 3)).card) := by
  let LU : ∀ {m : ℕ}, Finset (Finset (Fin m)) → Finset (Fin m) → Finset (Finset (Fin m)) :=
    fun L b => (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)
  let bZero : ∀ {m : ℕ}, Finset (Finset (Fin m)) → Finset (Fin m) → Finset (Fin m) :=
    fun L b => b.filter (fun x => ∀ a ∈ LU L b, x ∉ a)
  let classOf : ∀ {m k : ℕ} {S : Finset (Finset (Fin m))}, (S → Fin k) → Fin k → Finset (Finset (Fin m)) :=
    fun {m k S} cU c => (S.attach.filter (fun A => cU A = c)).image Subtype.val
  let UcovOf : ∀ {m k : ℕ} {S : Finset (Finset (Fin m))}, Finset (Fin m) → (S → Fin k) → Fin k → Finset (Fin m) :=
    fun {m k S} b cU c => (classOf cU c).biUnion (fun a => a ∩ (Finset.univ \ b))
  let lineU : Finset (Finset (Fin n)) → Finset (Fin n) → Fin n → Fin n → Finset (Fin n) :=
    fun L b y₁ y₂ => if h : ∃ a ∈ LU L b, y₁ ∈ a ∧ y₂ ∈ a then h.choose else ∅
  have lineU_spec : ∀ (L : Finset (Finset (Fin n))) (b : Finset (Fin n)),
      (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
      ∀ {y₁ y₂ : Fin n}, y₁ ∈ Finset.univ \ b → y₂ ∈ Finset.univ \ b → y₁ ≠ y₂ →
      lineU L b y₁ y₂ ∈ LU L b ∧ y₁ ∈ lineU L b y₁ y₂ ∧ y₂ ∈ lineU L b y₁ y₂ := by
    intro L b hcov y₁ y₂ hy₁ hy₂ hne
    have hex : ∃ a ∈ LU L b, y₁ ∈ a ∧ y₂ ∈ a := by
      obtain ⟨e, heL, h1, h2⟩ := hcov y₁ y₂ hne
      have heb : e ≠ b := fun h => (Finset.mem_sdiff.mp hy₁).2 (h ▸ h1)
      have hcard : 2 ≤ (e ∩ (Finset.univ \ b)).card := by
        have hsub : ({y₁, y₂} : Finset (Fin n)) ⊆ e ∩ (Finset.univ \ b) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
        exact (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heb, heL⟩, hcard⟩, h1, h2⟩
    dsimp only [lineU]; rw [dif_pos hex]; exact hex.choose_spec
  have lineU_eq : ∀ (L : Finset (Finset (Fin n))) (b : Finset (Fin n)),
      (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
      (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
      ∀ {a : Finset (Fin n)}, a ∈ LU L b → ∀ {y₁ y₂ : Fin n},
      y₁ ∈ Finset.univ \ b → y₂ ∈ Finset.univ \ b → y₁ ≠ y₂ →
      y₁ ∈ a → y₂ ∈ a → a = lineU L b y₁ y₂ := by
    intro L b hlin hcov a ha y₁ y₂ hy₁ hy₂ hne h1 h2
    obtain ⟨hLU, hl1, hl2⟩ := lineU_spec L b hcov hy₁ hy₂ hne
    by_contra hdiff
    have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2
    have hlL : lineU L b y₁ y₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp hLU).1).2
    have hsub : ({y₁, y₂} : Finset (Fin n)) ⊆ a ∩ lineU L b y₁ y₂ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
    have h2le : 2 ≤ (a ∩ lineU L b y₁ y₂).card := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
    have := hlin a haL _ hlL hdiff; omega
  obtain ⟨petF, petEdges, petF_valid, petEdges_props, petF_double_cover⟩ := exists_petersen_1factors
  change (LU L b).card = 10 at hcard10
  change ∀ a ∈ LU L b, (a ∩ (Finset.univ \ b)).card = 2 at hall2
  let U := Finset.univ \ b
  have hU5 : U.card = 5 := hu5
  let eU : Fin 5 ≃ { y : Fin n // y ∈ U } :=
    (Fintype.equivFinOfCardEq (by simp only [Fintype.card_coe]; exact hU5)).symm
  let edgeL : Fin 5 × Fin 5 → Finset (Fin n) := fun p => lineU L b (eU p.1).1 (eU p.2).1
  have hedgeL_spec : ∀ p : Fin 5 × Fin 5, p.1 < p.2 →
      edgeL p ∈ LU L b ∧ (eU p.1).1 ∈ edgeL p ∧ (eU p.2).1 ∈ edgeL p ∧
      edgeL p ∩ U = {(eU p.1).1, (eU p.2).1} := by
    intro p hp
    have hne : (eU p.1).1 ≠ (eU p.2).1 := fun h => hp.ne (eU.injective (Subtype.ext h))
    obtain ⟨hLU, h1, h2⟩ := lineU_spec L b hcov (eU p.1).2 (eU p.2).2 hne
    have hsub : ({(eU p.1).1, (eU p.2).1} : Finset (Fin n)) ⊆ edgeL p ∩ U := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨h1, (eU p.1).2⟩
      · exact Finset.mem_inter.mpr ⟨h2, (eU p.2).2⟩
    exact ⟨hLU, h1, h2, (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hall2 _ hLU])).symm⟩
  have hedgeL_inj : ∀ p q : Fin 5 × Fin 5, p.1 < p.2 → q.1 < q.2 → edgeL p = edgeL q → p = q := by
    intro p q hp hq heq
    have hUeq : ({(eU p.1).1, (eU p.2).1} : Finset (Fin n)) = {(eU q.1).1, (eU q.2).1} := by
      rw [← (hedgeL_spec p hp).2.2.2, ← (hedgeL_spec q hq).2.2.2, heq]
    have h1 : (eU p.1).1 ∈ ({(eU q.1).1, (eU q.2).1} : Finset (Fin n)) := hUeq ▸ by simp
    have h2 : (eU p.2).1 ∈ ({(eU q.1).1, (eU q.2).1} : Finset (Fin n)) := hUeq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have h1' : p.1 = q.1 ∨ p.1 = q.2 := h1.imp (fun h => eU.injective (Subtype.ext h)) (fun h => eU.injective (Subtype.ext h))
    have h2' : p.2 = q.1 ∨ p.2 = q.2 := h2.imp (fun h => eU.injective (Subtype.ext h)) (fun h => eU.injective (Subtype.ext h))
    rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
    · exact absurd (h1'.trans h2'.symm) hp.ne
    · exact Prod.ext h1' h2'
    · exact absurd (lt_trans hp (h2'.symm ▸ hq)) (by rw [h1']; exact lt_irrefl _)
    · exact absurd (h1'.trans h2'.symm) hp.ne
  let badPet : Finset ((Fin 5 × Fin 5) × (Fin 5 × Fin 5)) :=
    petEdges.toFinset.filter (fun p => ¬ Disjoint (edgeL p.1) (edgeL p.2))
  have hbad_disj : ∀ p ∈ badPet, ∀ q ∈ badPet, p ≠ q →
      p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
    have hhelper : ∀ (e e₁ e₂ : Fin 5 × Fin 5),
        e.1 < e.2 → e₁.1 < e₁.2 → e₂.1 < e₂.2 → e₁ ≠ e₂ →
        Disjoint ({e.1, e.2} : Finset (Fin 5)) {e₁.1, e₁.2} →
        Disjoint ({e.1, e.2} : Finset (Fin 5)) {e₂.1, e₂.2} →
        ¬ Disjoint (edgeL e) (edgeL e₁) → ¬ Disjoint (edgeL e) (edgeL e₂) → False := by
      intro e e₁ e₂ he he₁ he₂ hne hd1 hd2 hcl1 hcl2
      have hdu1 : Disjoint (edgeL e ∩ U) (edgeL e₁ ∩ U) := by
        rw [(hedgeL_spec e he).2.2.2, (hedgeL_spec e₁ he₁).2.2.2]
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
        · exact Finset.disjoint_left.mp hd1 (Finset.mem_insert_self e.1 _) (by rw [eU.injective (Subtype.ext h)]; simp)
        · exact Finset.disjoint_left.mp hd1 (Finset.mem_insert_self e.1 _) (by rw [eU.injective (Subtype.ext h)]; simp)
        · exact Finset.disjoint_left.mp hd1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self e.2)) (by rw [eU.injective (Subtype.ext h)]; simp)
        · exact Finset.disjoint_left.mp hd1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self e.2)) (by rw [eU.injective (Subtype.ext h)]; simp)
      have hdu2 : Disjoint (edgeL e ∩ U) (edgeL e₂ ∩ U) := by
        rw [(hedgeL_spec e he).2.2.2, (hedgeL_spec e₂ he₂).2.2.2]
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
        · exact Finset.disjoint_left.mp hd2 (Finset.mem_insert_self e.1 _) (by rw [eU.injective (Subtype.ext h)]; simp)
        · exact Finset.disjoint_left.mp hd2 (Finset.mem_insert_self e.1 _) (by rw [eU.injective (Subtype.ext h)]; simp)
        · exact Finset.disjoint_left.mp hd2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self e.2)) (by rw [eU.injective (Subtype.ext h)]; simp)
        · exact Finset.disjoint_left.mp hd2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self e.2)) (by rw [eU.injective (Subtype.ext h)]; simp)
      have hmeet12 : ((edgeL e₁ ∩ edgeL e₂) ∩ U).Nonempty := by
        have hsub1 : ({e₁.1, e₁.2} : Finset (Fin 5)) ⊆ Finset.univ \ {e.1, e.2} := fun x hx =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => Finset.disjoint_left.mp hd1 h hx⟩
        have hsub2 : ({e₂.1, e₂.2} : Finset (Fin 5)) ⊆ Finset.univ \ {e.1, e.2} := fun x hx =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => Finset.disjoint_left.mp hd2 h hx⟩
        have hcard_u : (Finset.univ \ ({e.1, e.2} : Finset (Fin 5))).card = 3 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            Finset.card_pair he.ne]
        have hne_inter : (({e₁.1, e₁.2} : Finset (Fin 5)) ∩ {e₂.1, e₂.2}).Nonempty := by
          by_contra hem
          have hd12 : Disjoint ({e₁.1, e₁.2} : Finset (Fin 5)) {e₂.1, e₂.2} :=
            Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hem)
          have := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
          rw [Finset.card_union_of_disjoint hd12, Finset.card_pair he₁.ne, Finset.card_pair he₂.ne, hcard_u] at this
          omega
        obtain ⟨w, hw⟩ := hne_inter
        obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
        refine ⟨(eU w).1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨?_, ?_⟩, (eU w).2⟩⟩
        · have : (eU w).1 ∈ edgeL e₁ ∩ U := by
            rw [(hedgeL_spec e₁ he₁).2.2.2]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 ⊢; rcases hw1 with rfl | rfl <;> tauto
          exact (Finset.mem_inter.mp this).1
        · have : (eU w).1 ∈ edgeL e₂ ∩ U := by
            rw [(hedgeL_spec e₂ he₂).2.2.2]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw2 ⊢; rcases hw2 with rfl | rfl <;> tauto
          exact (Finset.mem_inter.mp this).1
      have hor := not_both_clash L b hb hlin (hedgeL_spec e he).1 (hedgeL_spec e₁ he₁).1 (hedgeL_spec e₂ he₂).1
        (fun h => hne (hedgeL_inj e₁ e₂ he₁ he₂ h)) hdu1 hdu2 hmeet12
      exact hor.elim hcl1 hcl2
    have hpe_props : ∀ p ∈ petEdges, p.1.1 < p.1.2 ∧ p.2.1 < p.2.2 ∧
        Disjoint ({p.1.1, p.1.2} : Finset (Fin 5)) {p.2.1, p.2.2} := by
      intro p hp; obtain ⟨h1, h2, _, _, h3, h4, h5, h6⟩ := petEdges_props p hp
      refine ⟨h1, h2, Finset.disjoint_left.mpr fun x hx1 hx2 => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact h3 h
      · exact h4 h
      · exact h5 h
      · exact h6 h
    intro p hp q hq hne
    obtain ⟨hpM, hpCl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqM, hqCl⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp1, hp2, hpd⟩ := hpe_props p (List.mem_toFinset.mp hpM)
    obtain ⟨hq1, hq2, hqd⟩ := hpe_props q (List.mem_toFinset.mp hqM)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq; exact hhelper p.1 p.2 q.2 hp1 hp2 hq2 (fun h => hne (Prod.ext heq h)) hpd (heq ▸ hqd) hpCl (heq ▸ hqCl)
    · intro heq; exact hhelper p.1 p.2 q.1 hp1 hp2 hq1 (fun h => by
        have h1 := (petEdges_props p (List.mem_toFinset.mp hpM)).2.2.1
        have h2 := (petEdges_props q (List.mem_toFinset.mp hqM)).2.2.1
        rw [heq, h] at h1; exact lt_irrefl _ (lt_trans h1 h2)) hpd (heq ▸ hqd.symm) hpCl (fun hd => (heq ▸ hqCl) hd.symm)
    · intro heq; exact hhelper p.2 p.1 q.2 hp2 hp1 hq2 (fun h => by
        have h1 := (petEdges_props p (List.mem_toFinset.mp hpM)).2.2.1
        have h2 := (petEdges_props q (List.mem_toFinset.mp hqM)).2.2.1
        rw [heq, h] at h1; exact lt_irrefl _ (lt_trans h1 h2)) hpd.symm (heq ▸ hqd) (fun hd => hpCl hd.symm) (heq ▸ hqCl)
    · intro heq; exact hhelper p.2 p.1 q.1 hp2 hp1 hq1 (fun h => hne (Prod.ext h heq)) hpd.symm (heq ▸ hqd.symm)
        (fun hd => hpCl hd.symm) (fun hd => (heq ▸ hqCl) hd.symm)
  have hbad_le5 : badPet.card ≤ 5 := by
    suffices ∀ S : Finset ((Fin 5 × Fin 5) × (Fin 5 × Fin 5)),
        S ⊆ petEdges.toFinset →
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) →
        S.card ≤ 5 from this badPet (Finset.filter_subset _ _) hbad_disj
    intro S hS_sub hS_disj
    let usedE : Finset (Fin 5 × Fin 5) := S.biUnion (fun p => {p.1, p.2})
    have hcard_u : usedE.card = 2 * S.card := by
      dsimp only [usedE]
      rw [Finset.card_biUnion (fun p hp q hq hne => Finset.disjoint_left.mpr fun x hx1 hx2 => by
        obtain ⟨h1, h2, h3, h4⟩ := hS_disj p hp q hq hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> first | exact h1 h | exact h2 h | exact h3 h | exact h4 h)]
      rw [Finset.sum_congr rfl (fun p hp => Finset.card_pair
        (petEdges_props p (List.mem_toFinset.mp (hS_sub hp))).2.2.2.1),
        Finset.sum_const, smul_eq_mul, mul_comm]
    let L10 : List (Fin 5 × Fin 5) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
    have hsub10 : usedE ⊆ L10.toFinset := by
      intro x hx
      obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx
      have h12 := petEdges_props p (List.mem_toFinset.mp (hS_sub hp))
      have hlt : x.1 < x.2 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
        rcases hxp with rfl | rfl
        · exact h12.1
        · exact h12.2.1
      rw [List.mem_toFinset]
      exact mem_fin5_pairs x.1 x.2 hlt
    have hle10 : usedE.card ≤ 10 := (Finset.card_le_card hsub10).trans (List.toFinset_card_le L10)
    omega
  have hsum_bad : ∑ k : Fin 6, ((petF k).toFinset ∩ badPet).card = 2 * badPet.card := by
    calc ∑ k : Fin 6, ((petF k).toFinset ∩ badPet).card
        = ∑ k : Fin 6, ∑ p ∈ badPet, (if p ∈ petF k then 1 else 0) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1; ext p; simp [Finset.mem_inter, and_comm]
      _ = ∑ p ∈ badPet, ∑ k : Fin 6, (if p ∈ petF k then 1 else 0) := Finset.sum_comm
      _ = ∑ p ∈ badPet, 2 := Finset.sum_congr rfl fun p hp => by
            rw [Finset.sum_boole, Nat.cast_id]
            exact petF_double_cover p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
      _ = 2 * badPet.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hex_k : ∃ k : Fin 6, ((petF k).toFinset ∩ badPet).card ≤ 1 := by
    by_contra hnone; push Not at hnone
    have hge12 : 12 ≤ ∑ k : Fin 6, ((petF k).toFinset ∩ badPet).card := by
      calc 12 = ∑ _k : Fin 6, 2 := by decide
        _ ≤ ∑ k : Fin 6, ((petF k).toFinset ∩ badPet).card := Finset.sum_le_sum fun k _ => hnone k
    omega
  obtain ⟨k₀, hk₀⟩ := hex_k
  let goodF : Finset ((Fin 5 × Fin 5) × (Fin 5 × Fin 5)) := (petF k₀).toFinset \ badPet
  have hgoodF_card : 4 ≤ goodF.card := by
    have h5 : (petF k₀).toFinset.card = 5 := by
      rw [List.toFinset_card_of_nodup (petF_valid k₀).2.1, (petF_valid k₀).1]
    have hpart := Finset.card_sdiff_add_card_inter (petF k₀).toFinset badPet
    dsimp only [goodF]; omega
  obtain ⟨pick4, hpick4_sub, hpick4_card⟩ := Finset.exists_subset_card_eq hgoodF_card
  let toPair : ((Fin 5 × Fin 5) × (Fin 5 × Fin 5)) → Finset (Finset (Fin n)) :=
    fun p => {edgeL p.1, edgeL p.2}
  have htoPair_inj : Set.InjOn toPair (pick4 : Set _) := by
    intro p hp q hq heq
    by_contra hne
    have hpF : p ∈ petF k₀ := List.mem_toFinset.mp (Finset.mem_sdiff.mp (hpick4_sub hp)).1
    have hqF : q ∈ petF k₀ := List.mem_toFinset.mp (Finset.mem_sdiff.mp (hpick4_sub hq)).1
    have hpp := (petF_valid k₀).2.2.1 p hpF
    have hqp := (petF_valid k₀).2.2.1 q hqF
    have hdisj_pq := (petF_valid k₀).2.2.2 p hpF q hqF hne
    dsimp only [toPair] at heq
    have hmem : edgeL p.1 ∈ ({edgeL q.1, edgeL q.2} : Finset (Finset (Fin n))) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact hdisj_pq.1 (hedgeL_inj _ _ hpp.2.1 hqp.2.1 h)
    · exact hdisj_pq.2.1 (hedgeL_inj _ _ hpp.2.1 hqp.2.2.1 h)
  let pairs := pick4.image toPair
  have hpairs_card : pairs.card = 4 := by rw [Finset.card_image_of_injOn htoPair_inj, hpick4_card]
  obtain ⟨k, cU, hk_eq, hc_prop, hc_cnt⟩ := exists_coloring_of_pairs b (LU L b \ ∅) pairs
    (fun P hP => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hP
      have hpF := List.mem_toFinset.mp (Finset.mem_sdiff.mp (hpick4_sub hp)).1
      have hpp := (petF_valid k₀).2.2.1 p hpF
      exact Finset.card_pair fun h => by
        have := hedgeL_inj _ _ hpp.2.1 hpp.2.2.1 h
        exact hpp.2.2.2.1 (congrArg Prod.fst this))
    (fun P hP x hx => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hP
      have hpF := List.mem_toFinset.mp (Finset.mem_sdiff.mp (hpick4_sub hp)).1
      have hpp := (petF_valid k₀).2.2.1 p hpF
      refine Finset.mem_sdiff.mpr ⟨?_, Finset.notMem_empty _⟩
      simp only [toPair, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (hedgeL_spec _ hpp.2.1).1
      · exact (hedgeL_spec _ hpp.2.2.1).1)
    (fun P hP x₁ h₁ x₂ h₂ hne => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hP
      have hp_sd := Finset.mem_sdiff.mp (hpick4_sub hp)
      have hpF := List.mem_toFinset.mp hp_sd.1
      have hdisj_p : Disjoint (edgeL p.1) (edgeL p.2) := by
        by_contra hnd
        exact hp_sd.2 (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((petF_valid k₀).2.2.1 p hpF).1, hnd⟩)
      simp only [toPair, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · exact (hne rfl).elim
      · exact hdisj_p
      · exact hdisj_p.symm
      · exact (hne rfl).elim)
    (fun P₁ h₁ P₂ h₂ hne => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h₂
      have hpq : p ≠ q := fun h => hne (by rw [h])
      have hpF := List.mem_toFinset.mp (Finset.mem_sdiff.mp (hpick4_sub hp)).1
      have hqF := List.mem_toFinset.mp (Finset.mem_sdiff.mp (hpick4_sub hq)).1
      have hpp := (petF_valid k₀).2.2.1 p hpF
      have hqp := (petF_valid k₀).2.2.1 q hqF
      have hd := (petF_valid k₀).2.2.2 p hpF q hqF hpq
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      simp only [toPair, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact hd.1 (hedgeL_inj _ _ hpp.2.1 hqp.2.1 h)
      · exact hd.2.1 (hedgeL_inj _ _ hpp.2.1 hqp.2.2.1 h)
      · exact hd.2.2.1 (hedgeL_inj _ _ hpp.2.2.1 hqp.2.1 h)
      · exact hd.2.2.2 (hedgeL_inj _ _ hpp.2.2.1 hqp.2.2.1 h))
  have hk6 : k = 6 := by simp [hk_eq, hcard10, hpairs_card]
  have hR_card2 : ((LU L b \ ∅) \ pairs.biUnion id).card = 2 := by
    have hsub : pairs.biUnion id ⊆ LU L b \ ∅ := fun x hx => by
      obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.mp hx
      simp only [id_eq] at hxP
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hP
      have hpp := (petF_valid k₀).2.2.1 p (List.mem_toFinset.mp (Finset.mem_sdiff.mp (hpick4_sub hp)).1)
      refine Finset.mem_sdiff.mpr ⟨?_, Finset.notMem_empty _⟩
      simp only [toPair, Finset.mem_insert, Finset.mem_singleton] at hxP
      rcases hxP with rfl | rfl
      · exact (hedgeL_spec _ hpp.2.1).1
      · exact (hedgeL_spec _ hpp.2.2.1).1
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_biUnion (t := id) (fun P₁ h₁ P₂ h₂ hne => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
      have hpq : p ≠ q := fun h => hne (by rw [h])
      have hpF := List.mem_toFinset.mp (Finset.mem_sdiff.mp (hpick4_sub hp)).1
      have hqF := List.mem_toFinset.mp (Finset.mem_sdiff.mp (hpick4_sub hq)).1
      have hpp := (petF_valid k₀).2.2.1 p hpF
      have hqp := (petF_valid k₀).2.2.1 q hqF
      have hd := (petF_valid k₀).2.2.2 p hpF q hqF hpq
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      simp only [id_eq, toPair, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact hd.1 (hedgeL_inj _ _ hpp.2.1 hqp.2.1 h)
      · exact hd.2.1 (hedgeL_inj _ _ hpp.2.1 hqp.2.2.1 h)
      · exact hd.2.2.1 (hedgeL_inj _ _ hpp.2.2.1 hqp.2.1 h)
      · exact hd.2.2.2 (hedgeL_inj _ _ hpp.2.2.1 hqp.2.2.1 h))]
    simp only [id_eq]
    have h2p : ∑ P ∈ pairs, P.card = 8 := by
      rw [Finset.sum_congr rfl (g := fun _ => 2) (fun P hP => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hP
        have hpp := (petF_valid k₀).2.2.1 p (List.mem_toFinset.mp (Finset.mem_sdiff.mp (hpick4_sub hp)).1)
        dsimp only [toPair]
        exact Finset.card_pair fun h => hpp.2.2.2.1 (congrArg Prod.fst (hedgeL_inj _ _ hpp.2.1 hpp.2.2.1 h))),
        Finset.sum_const, smul_eq_mul, hpairs_card]
    rw [h2p]; simp [hcard10]
  refine ⟨k, cU, by omega, hc_prop, Or.inr ?_, Or.inr ?_⟩
  · have h4 := hc_cnt 4
    have hpf : pairs.filter (fun P => (P.biUnion (fun a => a ∩ U)).card ≤ 4) = pairs :=
      Finset.filter_true_of_mem fun P hP => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hP
        have hpp := (petF_valid k₀).2.2.1 p (List.mem_toFinset.mp (Finset.mem_sdiff.mp (hpick4_sub hp)).1)
        calc ((toPair p).biUnion (fun a => a ∩ U)).card ≤ ∑ a ∈ toPair p, (a ∩ U).card := Finset.card_biUnion_le
          _ ≤ ∑ _a ∈ toPair p, 2 := Finset.sum_le_sum fun a ha => by
              simp only [toPair, Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl <;> exact le_of_eq (hall2 _ (by first | exact (hedgeL_spec _ hpp.2.1).1 | exact (hedgeL_spec _ hpp.2.2.1).1))
          _ ≤ 4 := by rw [Finset.sum_const, smul_eq_mul]; dsimp only [toPair]; have := Finset.card_le_two (a := edgeL p.1) (b := edgeL p.2); omega
    have hrf : ((LU L b \ ∅) \ pairs.biUnion id).filter (fun a => (a ∩ U).card ≤ 4) =
        (LU L b \ ∅) \ pairs.biUnion id := Finset.filter_true_of_mem fun a ha => by
      rw [hall2 a (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).1]; decide
    change (pairs.filter (fun P => (P.biUnion (fun a => a ∩ U)).card ≤ 4)).card +
      (((LU L b \ ∅) \ pairs.biUnion id).filter (fun a => (a ∩ U).card ≤ 4)).card ≤
      (Finset.univ.filter (fun c : Fin k => (UcovOf b cU c).card ≤ 4)).card at h4
    rw [hpf, hrf, hpairs_card, hR_card2] at h4
    have hall4 : Finset.univ.filter (fun c : Fin k => (UcovOf b cU c).card ≤ 4) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    intro c
    have hc_mem : c ∈ Finset.univ.filter (fun c : Fin k => (UcovOf b cU c).card ≤ 4) := by
      rw [hall4]; exact Finset.mem_univ c
    exact (Finset.mem_filter.mp hc_mem).2
  · have h3 := hc_cnt 3
    have hrf : ((LU L b \ ∅) \ pairs.biUnion id).filter (fun a => (a ∩ U).card ≤ 3) =
        (LU L b \ ∅) \ pairs.biUnion id := Finset.filter_true_of_mem fun a ha => by
      rw [hall2 a (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).1]; decide
    change _ + (((LU L b \ ∅) \ pairs.biUnion id).filter (fun a => (a ∩ U).card ≤ 3)).card ≤
      (Finset.univ.filter (fun c : Fin k => (UcovOf b cU c).card ≤ 3)).card at h3
    change 2 ≤ (Finset.univ.filter (fun c : Fin k => (UcovOf b cU c).card ≤ 3)).card
    rw [hrf, hR_card2] at h3; omega
set_option maxHeartbeats 1200000 in
theorem u5_chi_le_6 {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu5 : (Finset.univ \ b).card = 5) :
    ∃ (k : ℕ) (cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ ∅) → Fin k),
      k ≤ 6 ∧
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B) ∧
      (k = 1 ∨ ∀ c : Fin k, ((((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ ∅).attach.filter (fun A => cU A = c)).image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b))).card ≤ 4) ∧
      (k ≤ 5 ∨ 2 ≤ (Finset.univ.filter (fun c : Fin k => ((((((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ ∅).attach.filter (fun A => cU A = c)).image Subtype.val).biUnion (fun a => a ∩ (Finset.univ \ b))).card ≤ 3)).card) := by
  let LU : ∀ {m : ℕ}, Finset (Finset (Fin m)) → Finset (Fin m) → Finset (Finset (Fin m)) :=
    fun L b => (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)
  let bZero : ∀ {m : ℕ}, Finset (Finset (Fin m)) → Finset (Fin m) → Finset (Fin m) :=
    fun L b => b.filter (fun x => ∀ a ∈ LU L b, x ∉ a)
  let classOf : ∀ {m k : ℕ} {S : Finset (Finset (Fin m))}, (S → Fin k) → Fin k → Finset (Finset (Fin m)) :=
    fun {m k S} cU c => (S.attach.filter (fun A => cU A = c)).image Subtype.val
  let UcovOf : ∀ {m k : ℕ} {S : Finset (Finset (Fin m))}, Finset (Fin m) → (S → Fin k) → Fin k → Finset (Fin m) :=
    fun {m k S} b cU c => (classOf cU c).biUnion (fun a => a ∩ (Finset.univ \ b))
  let lineU : Finset (Finset (Fin n)) → Finset (Fin n) → Fin n → Fin n → Finset (Fin n) :=
    fun L b y₁ y₂ => if h : ∃ a ∈ LU L b, y₁ ∈ a ∧ y₂ ∈ a then h.choose else ∅
  have lineU_spec : ∀ (L : Finset (Finset (Fin n))) (b : Finset (Fin n)),
      (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
      ∀ {y₁ y₂ : Fin n}, y₁ ∈ Finset.univ \ b → y₂ ∈ Finset.univ \ b → y₁ ≠ y₂ →
      lineU L b y₁ y₂ ∈ LU L b ∧ y₁ ∈ lineU L b y₁ y₂ ∧ y₂ ∈ lineU L b y₁ y₂ := by
    intro L b hcov y₁ y₂ hy₁ hy₂ hne
    have hex : ∃ a ∈ LU L b, y₁ ∈ a ∧ y₂ ∈ a := by
      obtain ⟨e, heL, h1, h2⟩ := hcov y₁ y₂ hne
      have heb : e ≠ b := fun h => (Finset.mem_sdiff.mp hy₁).2 (h ▸ h1)
      have hcard : 2 ≤ (e ∩ (Finset.univ \ b)).card := by
        have hsub : ({y₁, y₂} : Finset (Fin n)) ⊆ e ∩ (Finset.univ \ b) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
        exact (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heb, heL⟩, hcard⟩, h1, h2⟩
    dsimp only [lineU]; rw [dif_pos hex]; exact hex.choose_spec
  have lineU_eq : ∀ (L : Finset (Finset (Fin n))) (b : Finset (Fin n)),
      (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
      (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
      ∀ {a : Finset (Fin n)}, a ∈ LU L b → ∀ {y₁ y₂ : Fin n},
      y₁ ∈ Finset.univ \ b → y₂ ∈ Finset.univ \ b → y₁ ≠ y₂ →
      y₁ ∈ a → y₂ ∈ a → a = lineU L b y₁ y₂ := by
    intro L b hlin hcov a ha y₁ y₂ hy₁ hy₂ hne h1 h2
    obtain ⟨hLU, hl1, hl2⟩ := lineU_spec L b hcov hy₁ hy₂ hne
    by_contra hdiff
    have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2
    have hlL : lineU L b y₁ y₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp hLU).1).2
    have hsub : ({y₁, y₂} : Finset (Fin n)) ⊆ a ∩ lineU L b y₁ y₂ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
    have h2le : 2 ≤ (a ∩ lineU L b y₁ y₂).card := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
    have := hlin a haL _ hlL hdiff; omega
  let U := Finset.univ \ b
  have hU5 : U.card = 5 := hu5
  by_cases hle6 : (LU L b).card ≤ 6
  · let e : ↑(LU L b \ ∅) ≃ Fin (LU L b).card := Fintype.equivFinOfCardEq (by simp [Fintype.card_coe])
    have hc_prop : ∀ A B : ↑(LU L b \ ∅), A ≠ B → (A.1 ∩ B.1).Nonempty → e A ≠ e B :=
      fun _ _ hne _ heq => hne (e.injective heq)
    have hUcov_eq : ∀ c : Fin (LU L b).card, UcovOf b e c = (e.symm c).1 ∩ U := by
      intro c; ext z; simp only [UcovOf, classOf, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_attach, true_and, Finset.mem_inter]; constructor
      · rintro ⟨_, ⟨B, hB, rfl⟩, hzB, hzU⟩
        have hBA : B = e.symm c := e.injective (by simp [hB])
        exact ⟨hBA ▸ hzB, hzU⟩
      · rintro ⟨hzA, hzU⟩; exact ⟨(e.symm c).1, ⟨e.symm c, by simp, rfl⟩, hzA, hzU⟩
    refine ⟨(LU L b).card, e, hle6, hc_prop, ?_, ?_⟩
    · by_cases h1 : (LU L b).card = 1
      · exact Or.inl h1
      · right; intro c; change (UcovOf b e c).card ≤ 4; rw [hUcov_eq c]
        by_contra hgt4
        have hge5 : 5 ≤ ((e.symm c).1 ∩ U).card := by omega
        have heqU : (e.symm c).1 ∩ U = U := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        have hsum := lu_offDiag_sum L b hb hlin hcov
        have haLU : (e.symm c).1 ∈ LU L b := (Finset.mem_sdiff.mp (e.symm c).2).1
        have hsplit := Finset.add_sum_erase (LU L b) (fun x => (x ∩ U).card * ((x ∩ U).card - 1)) haLU
        rw [heqU, hU5] at hsplit
        have hsum20 : ∑ x ∈ LU L b, (x ∩ U).card * ((x ∩ U).card - 1) = 20 := by simpa [U, hu5] using hsum
        have hrest0 : ∑ x ∈ (LU L b).erase (e.symm c).1, (x ∩ U).card * ((x ∩ U).card - 1) = 0 := by omega
        have her_empty : (LU L b).erase (e.symm c).1 = ∅ := by
          by_contra hne
          obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have hx2 : 2 ≤ (x ∩ U).card := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
          have hpos : 2 ≤ (x ∩ U).card * ((x ∩ U).card - 1) := Nat.mul_le_mul hx2 (by omega : 1 ≤ (x ∩ U).card - 1)
          have hle := Finset.single_le_sum (f := fun y => (y ∩ U).card * ((y ∩ U).card - 1)) (fun _ _ => Nat.zero_le _) hx
          omega
        have hce := Finset.card_erase_of_mem haLU
        rw [her_empty, Finset.card_empty] at hce
        have hposLU : 1 ≤ (LU L b).card := Finset.card_pos.mpr ⟨_, haLU⟩
        omega
    · by_cases h5 : (LU L b).card ≤ 5
      · exact Or.inl h5
      · right; have hcard6 : (LU L b).card = 6 := by omega
        have hall3 : ∀ c : Fin (LU L b).card, (UcovOf b e c).card ≤ 3 := by
          intro c; rw [hUcov_eq c]; by_contra hgt3
          have hge4 : 4 ≤ ((e.symm c).1 ∩ U).card := by omega
          have h12 : 12 ≤ ((e.symm c).1 ∩ U).card * (((e.symm c).1 ∩ U).card - 1) :=
            Nat.mul_le_mul hge4 (by omega : 3 ≤ ((e.symm c).1 ∩ U).card - 1)
          have haLU : (e.symm c).1 ∈ LU L b := (Finset.mem_sdiff.mp (e.symm c).2).1
          have hsplit := Finset.add_sum_erase (LU L b) (fun x => (x ∩ U).card * ((x ∩ U).card - 1)) haLU
          have hrest : 2 * ((LU L b).erase (e.symm c).1).card ≤
              ∑ x ∈ (LU L b).erase (e.symm c).1, (x ∩ U).card * ((x ∩ U).card - 1) := by
            rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_le_sum fun x hx => by
              have hx2 : 2 ≤ (x ∩ U).card := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
              exact Nat.mul_le_mul hx2 (by omega : 1 ≤ (x ∩ U).card - 1)
          have her5 : ((LU L b).erase (e.symm c).1).card = 5 := by rw [Finset.card_erase_of_mem haLU, hcard6]
          have hsum20 : ∑ x ∈ LU L b, (x ∩ U).card * ((x ∩ U).card - 1) = 20 := by
            simpa [U, hu5] using lu_offDiag_sum L b hb hlin hcov
          omega
        have hfilt : Finset.univ.filter (fun c : Fin (LU L b).card => (UcovOf b e c).card ≤ 3) = Finset.univ := by
          ext c; simp [hall3 c]
        change 2 ≤ (Finset.univ.filter (fun c : Fin (LU L b).card => (UcovOf b e c).card ≤ 3)).card
        rw [hfilt, Finset.card_univ, Fintype.card_fin, hcard6]; omega
  · -- |LU L b| ≥ 7: no block has |a ∩ U| ≥ 4 (else sum ≥ 12 + 6*2 = 24 > 20), so all have size 2 or 3
    have hsum20 : ∑ x ∈ LU L b, (x ∩ U).card * ((x ∩ U).card - 1) = 20 := by
      simpa [U, hu5] using lu_offDiag_sum L b hb hlin hcov
    have hle3 : ∀ a ∈ LU L b, (a ∩ U).card ≤ 3 := by
      intro a ha; by_contra hgt3
      have hge4 : 4 ≤ (a ∩ U).card := by omega
      have h12 : 12 ≤ (a ∩ U).card * ((a ∩ U).card - 1) := Nat.mul_le_mul hge4 (by omega : 3 ≤ (a ∩ U).card - 1)
      have hsplit := Finset.add_sum_erase (LU L b) (fun x => (x ∩ U).card * ((x ∩ U).card - 1)) ha
      have hrest : 2 * ((LU L b).erase a).card ≤ ∑ x ∈ (LU L b).erase a, (x ∩ U).card * ((x ∩ U).card - 1) := by
        rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun x hx => by
          have hx2 : 2 ≤ (x ∩ U).card := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
          exact Nat.mul_le_mul hx2 (by omega : 1 ≤ (x ∩ U).card - 1)
      rw [Finset.card_erase_of_mem ha] at hrest; omega
    let L3U := (LU L b).filter (fun a => (a ∩ U).card = 3)
    let L2U := (LU L b).filter (fun a => (a ∩ U).card = 2)
    have hpartU : LU L b = L3U ∪ L2U := by
      ext a; simp only [L3U, L2U, Finset.mem_union, Finset.mem_filter]; constructor
      · intro ha; have h2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp ha).2; have h3 := hle3 a ha
        by_cases h : (a ∩ U).card = 3
        · exact Or.inl ⟨ha, h⟩
        · exact Or.inr ⟨ha, by omega⟩
      · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    have hdisj23 : Disjoint L3U L2U := Finset.disjoint_left.mpr fun a h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hsum_split : 6 * L3U.card + 2 * L2U.card = 20 := by
      rw [hpartU, Finset.sum_union hdisj23] at hsum20
      have s3 : ∑ x ∈ L3U, (x ∩ U).card * ((x ∩ U).card - 1) = 6 * L3U.card := by
        rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const, smul_eq_mul, mul_comm]
      have s2 : ∑ x ∈ L2U, (x ∩ U).card * ((x ∩ U).card - 1) = 2 * L2U.card := by
        rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    have hLU_cnt : (LU L b).card = L3U.card + L2U.card := by rw [hpartU, Finset.card_union_of_disjoint hdisj23]
    have hL3_cases : L3U.card = 1 ∨ L3U.card = 0 := by omega
    rcases hL3_cases with h1tri | h0tri
    · -- Case |LU| = 8 (1 triple T + 1 pair + K_{3,2}, C_6 = P_1 ∪ P_2 pigeonhole!)
      have hcard8 : (LU L b).card = 8 := by omega
      obtain ⟨T, hT_eq⟩ := Finset.card_eq_one.mp h1tri
      have hT_mem : T ∈ L3U := hT_eq ▸ Finset.mem_singleton_self T
      obtain ⟨hTLU, hT3⟩ := Finset.mem_filter.mp hT_mem
      have hRest_card : (U \ (T ∩ U)).card = 2 := by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hU5, hT3]
      obtain ⟨v3, v4, hv34, hRest_eq⟩ := Finset.card_eq_two.mp hRest_card
      obtain ⟨v0, v1, v2, hv01, hv02, hv12, hT_pts⟩ := Finset.card_eq_three.mp hT3
      have hv_U : v0 ∈ U ∧ v1 ∈ U ∧ v2 ∈ U ∧ v3 ∈ U ∧ v4 ∈ U := by
        refine ⟨(Finset.mem_inter.mp (by rw [hT_pts]; simp)).2, (Finset.mem_inter.mp (by rw [hT_pts]; simp)).2,
          (Finset.mem_inter.mp (by rw [hT_pts]; simp)).2,
          (Finset.mem_sdiff.mp (by rw [hRest_eq]; simp)).1, (Finset.mem_sdiff.mp (by rw [hRest_eq]; simp)).1⟩
      have hdisj_TR : ∀ x ∈ ({v0, v1, v2} : Finset (Fin n)), ∀ y ∈ ({v3, v4} : Finset (Fin n)), x ≠ y := by
        intro x hx y hy heq; subst heq
        exact (Finset.mem_sdiff.mp (hRest_eq ▸ hy)).2 (hT_pts ▸ hx)
      let xPt : Fin 3 → Fin n := fun i => match i.val with | 0 => v0 | 1 => v1 | _ => v2
      let yPt : Fin 2 → Fin n := fun j => match j.val with | 0 => v3 | _ => v4
      have hxPt_mem : ∀ i : Fin 3, xPt i ∈ ({v0, v1, v2} : Finset (Fin n)) := fun i => by fin_cases i <;> simp [xPt]
      have hyPt_mem : ∀ j : Fin 2, yPt j ∈ ({v3, v4} : Finset (Fin n)) := fun j => by fin_cases j <;> simp [yPt]
      have hxPt_U : ∀ i : Fin 3, xPt i ∈ U := fun i => by fin_cases i <;> simp [xPt, hv_U]
      have hyPt_U : ∀ j : Fin 2, yPt j ∈ U := fun j => by fin_cases j <;> simp [yPt, hv_U]
      have hxPt_inj : Function.Injective xPt := fun i₁ i₂ h => by
        fin_cases i₁ <;> fin_cases i₂ <;> dsimp only [xPt] at h
        all_goals first | rfl | exact absurd h hv01 | exact absurd h hv02 | exact absurd h hv12 | exact absurd h.symm hv01 | exact absurd h.symm hv02 | exact absurd h.symm hv12
      have hyPt_inj : Function.Injective yPt := fun j₁ j₂ h => by
        fin_cases j₁ <;> fin_cases j₂ <;> dsimp only [yPt] at h
        all_goals first | rfl | exact absurd h hv34 | exact absurd h.symm hv34
      let eL : Fin 3 → Fin 2 → Finset (Fin n) := fun i j => lineU L b (xPt i) (yPt j)
      have heL_mem : ∀ i j, eL i j ∈ LU L b ∧ xPt i ∈ eL i j ∧ yPt j ∈ eL i j := fun i j =>
        lineU_spec L b hcov (hxPt_U i) (hyPt_U j) (hdisj_TR _ (hxPt_mem i) _ (hyPt_mem j))
      have heL_neT : ∀ i j, eL i j ≠ T := by
        intro i j heq
        have hy : yPt j ∈ T ∩ U := Finset.mem_inter.mpr ⟨heq ▸ (heL_mem i j).2.2, hyPt_U j⟩
        exact (Finset.mem_sdiff.mp (hRest_eq ▸ hyPt_mem j)).2 hy
      have heL_card2 : ∀ i j, (eL i j ∩ U).card = 2 := by
        intro i j; have hmem := (heL_mem i j).1
        have h2 : 2 ≤ (eL i j ∩ U).card := (Finset.mem_filter.mp hmem).2
        have h3 := hle3 _ hmem
        by_contra hne2
        have : eL i j ∈ L3U := Finset.mem_filter.mpr ⟨hmem, by omega⟩
        rw [hT_eq, Finset.mem_singleton] at this; exact heL_neT i j this
      have heL_U : ∀ i j, eL i j ∩ U = {xPt i, yPt j} := by
        intro i j
        have hsub : ({xPt i, yPt j} : Finset (Fin n)) ⊆ eL i j ∩ U := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(heL_mem i j).2.1, hxPt_U i⟩
          · exact Finset.mem_inter.mpr ⟨(heL_mem i j).2.2, hyPt_U j⟩
        have hne_xy := hdisj_TR _ (hxPt_mem i) _ (hyPt_mem j)
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne_xy, heL_card2 i j])).symm
      have heL_inj : ∀ i₁ j₁ i₂ j₂, eL i₁ j₁ = eL i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
        intro i₁ j₁ i₂ j₂ heq
        have hUeq : ({xPt i₁, yPt j₁} : Finset (Fin n)) = {xPt i₂, yPt j₂} := by
          rw [← heL_U i₁ j₁, ← heL_U i₂ j₂, heq]
        have hx1 : xPt i₁ ∈ ({xPt i₂, yPt j₂} : Finset (Fin n)) := hUeq ▸ by simp
        have hy1 : yPt j₁ ∈ ({xPt i₂, yPt j₂} : Finset (Fin n)) := hUeq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hy1
        have hxi : xPt i₁ = xPt i₂ := hx1.resolve_right (hdisj_TR _ (hxPt_mem i₁) _ (hyPt_mem j₂))
        have hyj : yPt j₁ = yPt j₂ := hy1.resolve_left (hdisj_TR _ (hxPt_mem i₂) _ (hyPt_mem j₁)).symm
        exact ⟨hxPt_inj hxi, hyPt_inj hyj⟩
      have hdisj_U : ∀ i j : Fin 3, i ≠ j → Disjoint (eL i 0 ∩ U) (eL j 1 ∩ U) := by
        intro i j hij; rw [heL_U, heL_U]
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
        rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2
        · exact hij (hxPt_inj (h1.symm.trans h2))
        · exact hdisj_TR _ (hxPt_mem i) _ (hyPt_mem 1) (h1.symm.trans h2)
        · exact hdisj_TR _ (hxPt_mem j) _ (hyPt_mem 0) (h2.symm.trans h1)
        · exact hv34 (h1.symm.trans h2)
      have hstep_ok : ∀ i j₁ j₂ : Fin 3, i ≠ j₁ → i ≠ j₂ → j₁ ≠ j₂ →
          Disjoint (eL i 0) (eL j₁ 1) ∨ Disjoint (eL i 0) (eL j₂ 1) := by
        intro i j₁ j₂ h1 h2 h12
        refine not_both_clash L b hb hlin (heL_mem i 0).1 (heL_mem j₁ 1).1 (heL_mem j₂ 1).1
          (fun h => h12 (heL_inj j₁ 1 j₂ 1 h).1) (hdisj_U i j₁ h1) (hdisj_U i j₂ h2) ?_
        exact ⟨yPt 1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(heL_mem j₁ 1).2.2, (heL_mem j₂ 1).2.2⟩, hyPt_U 1⟩⟩
      -- 3 disjunctions => either P1 = {(0,1),(1,2),(2,0)} or P2 = {(0,2),(1,0),(2,1)} has >= 2 disjoint pairs!
      have h0 := hstep_ok 0 1 2 (by decide) (by decide) (by decide)
      have h1 := hstep_ok 1 2 0 (by decide) (by decide) (by decide)
      have h2 := hstep_ok 2 0 1 (by decide) (by decide) (by decide)
      have hex_2pairs : ∃ (a₁ b₁ a₂ b₂ : Fin 3), a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧
          Disjoint (eL a₁ 0) (eL b₁ 1) ∧ Disjoint (eL a₂ 0) (eL b₂ 1) := by
        rcases h0 with h01 | h02 <;> rcases h1 with h12 | h10 <;> rcases h2 with h20 | h21
        · exact ⟨0, 1, 1, 2, by decide, by decide, by decide, by decide, h01, h12⟩
        · exact ⟨0, 1, 1, 2, by decide, by decide, by decide, by decide, h01, h12⟩
        · exact ⟨0, 1, 2, 0, by decide, by decide, by decide, by decide, h01, h20⟩
        · exact ⟨1, 0, 2, 1, by decide, by decide, by decide, by decide, h10, h21⟩
        · exact ⟨1, 2, 2, 0, by decide, by decide, by decide, by decide, h12, h20⟩
        · exact ⟨0, 2, 2, 1, by decide, by decide, by decide, by decide, h02, h21⟩
        · exact ⟨0, 2, 1, 0, by decide, by decide, by decide, by decide, h02, h10⟩
        · exact ⟨0, 2, 1, 0, by decide, by decide, by decide, by decide, h02, h10⟩
      obtain ⟨a₁, b₁, a₂, b₂, hab1, hab2, ha12, hb12, hd1, hd2⟩ := hex_2pairs
      let P1 : Finset (Finset (Fin n)) := {eL a₁ 0, eL b₁ 1}
      let P2 : Finset (Finset (Fin n)) := {eL a₂ 0, eL b₂ 1}
      have hP12_disj : Disjoint P1 P2 := Finset.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [P1, P2, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · exact ha12 (heL_inj a₁ 0 a₂ 0 h).1
        · exact absurd (heL_inj a₁ 0 b₂ 1 h).2 (by decide : (0 : Fin 2) ≠ 1)
        · exact absurd (heL_inj b₁ 1 a₂ 0 h).2 (by decide : (1 : Fin 2) ≠ 0)
        · exact hb12 (heL_inj b₁ 1 b₂ 1 h).1
      have hP1_card : P1.card = 2 := Finset.card_pair (fun h => absurd (heL_inj a₁ 0 b₁ 1 h).2 (by decide : (0 : Fin 2) ≠ 1))
      have hP2_card : P2.card = 2 := Finset.card_pair (fun h => absurd (heL_inj a₂ 0 b₂ 1 h).2 (by decide : (0 : Fin 2) ≠ 1))
      have hP12_ne : P1 ≠ P2 := fun h => by
        have hem : P1 ∩ P1 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (h ▸ hP12_disj)
        rw [Finset.inter_self] at hem; rw [hem] at hP1_card; simp at hP1_card
      let pairs : Finset (Finset (Finset (Fin n))) := {P1, P2}
      have hpairs_card : pairs.card = 2 := Finset.card_pair hP12_ne
      obtain ⟨k, cU, hk_eq, hc_prop, hc_cnt⟩ := exists_coloring_of_pairs b (LU L b \ ∅) pairs
        (fun P hP => by rcases Finset.mem_insert.mp hP with rfl | h2'; exact hP1_card; rw [Finset.mem_singleton.mp h2']; exact hP2_card)
        (fun P hP x hx => Finset.mem_sdiff.mpr ⟨by
          rcases Finset.mem_insert.mp hP with rfl | h2'
          · simp only [P1, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact (heL_mem a₁ 0).1
            · exact (heL_mem b₁ 1).1
          · rw [Finset.mem_singleton.mp h2'] at hx
            simp only [P2, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact (heL_mem a₂ 0).1
            · exact (heL_mem b₂ 1).1,
          Finset.notMem_empty _⟩)
        (fun P hP x₁ h₁ x₂ h₂ hne => by
          rcases Finset.mem_insert.mp hP with rfl | h2'
          · simp only [P1, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
            rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
            · exact (hne rfl).elim
            · exact hd1
            · exact hd1.symm
            · exact (hne rfl).elim
          · rw [Finset.mem_singleton.mp h2'] at h₁ h₂
            simp only [P2, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
            rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
            · exact (hne rfl).elim
            · exact hd2
            · exact hd2.symm
            · exact (hne rfl).elim)
        (fun Q₁ h₁ Q₂ h₂ hne => by
          simp only [pairs, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
          rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
          · exact (hne rfl).elim
          · exact hP12_disj
          · exact hP12_disj.symm
          · exact (hne rfl).elim)
      have hk6 : k = 6 := by simp [hk_eq, hcard8, hpairs_card]
      have hP_U4 : ∀ P ∈ pairs, (P.biUnion (fun a => a ∩ U)).card ≤ 4 := by
        intro P hP
        calc (P.biUnion (fun a => a ∩ U)).card ≤ ∑ a ∈ P, (a ∩ U).card := Finset.card_biUnion_le
          _ ≤ ∑ _a ∈ P, 2 := Finset.sum_le_sum fun a ha => by
              rcases Finset.mem_insert.mp hP with rfl | h2'
              · simp only [P1, Finset.mem_insert, Finset.mem_singleton] at ha
                rcases ha with rfl | rfl
                · exact le_of_eq (heL_card2 a₁ 0)
                · exact le_of_eq (heL_card2 b₁ 1)
              · rw [Finset.mem_singleton.mp h2'] at ha
                simp only [P2, Finset.mem_insert, Finset.mem_singleton] at ha
                rcases ha with rfl | rfl
                · exact le_of_eq (heL_card2 a₂ 0)
                · exact le_of_eq (heL_card2 b₂ 1)
          _ = 4 := by
              rw [Finset.sum_const, smul_eq_mul]
              rcases Finset.mem_insert.mp hP with rfl | h2'
              · rw [hP1_card]
              · rw [Finset.mem_singleton.mp h2', hP2_card]
      have hR_U3 : ∀ a ∈ (LU L b \ ∅) \ pairs.biUnion id, (a ∩ U).card ≤ 3 := fun a ha =>
        hle3 a (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).1
      have hR_card4 : ((LU L b \ ∅) \ pairs.biUnion id).card = 4 := by
        have hsub : pairs.biUnion id ⊆ LU L b \ ∅ := fun x hx => by
          obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.mp hx
          simp only [id_eq] at hxP
          refine Finset.mem_sdiff.mpr ⟨?_, Finset.notMem_empty _⟩
          rcases Finset.mem_insert.mp hP with rfl | h2'
          · simp only [P1, Finset.mem_insert, Finset.mem_singleton] at hxP
            rcases hxP with rfl | rfl
            · exact (heL_mem a₁ 0).1
            · exact (heL_mem b₁ 1).1
          · rw [Finset.mem_singleton.mp h2'] at hxP
            simp only [P2, Finset.mem_insert, Finset.mem_singleton] at hxP
            rcases hxP with rfl | rfl
            · exact (heL_mem a₂ 0).1
            · exact (heL_mem b₂ 1).1
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_biUnion (t := id) (fun Q₁ h₁ Q₂ h₂ hne => by
          have h₁' := Finset.mem_coe.mp h₁
          have h₂' := Finset.mem_coe.mp h₂
          simp only [pairs, Finset.mem_insert, Finset.mem_singleton] at h₁' h₂'
          rcases h₁' with rfl | rfl <;> rcases h₂' with rfl | rfl
          · exact (hne rfl).elim
          · exact hP12_disj
          · exact hP12_disj.symm
          · exact (hne rfl).elim)]
        simp only [id_eq, pairs]
        rw [Finset.sum_pair hP12_ne, hP1_card, hP2_card]; simp [hcard8]
      refine ⟨k, cU, by omega, hc_prop, Or.inr ?_, Or.inr ?_⟩
      · have h4 := hc_cnt 4
        have hpf : pairs.filter (fun P => (P.biUnion (fun a => a ∩ U)).card ≤ 4) = pairs :=
          Finset.filter_true_of_mem hP_U4
        have hrf : ((LU L b \ ∅) \ pairs.biUnion id).filter (fun a => (a ∩ U).card ≤ 4) =
            (LU L b \ ∅) \ pairs.biUnion id := Finset.filter_true_of_mem (fun a ha => (hR_U3 a ha).trans (by decide))
        change (pairs.filter (fun P => (P.biUnion (fun a => a ∩ U)).card ≤ 4)).card +
          (((LU L b \ ∅) \ pairs.biUnion id).filter (fun a => (a ∩ U).card ≤ 4)).card ≤
          (Finset.univ.filter (fun c : Fin k => (UcovOf b cU c).card ≤ 4)).card at h4
        rw [hpf, hrf, hpairs_card, hR_card4] at h4
        have hall4 : Finset.univ.filter (fun c : Fin k => (UcovOf b cU c).card ≤ 4) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
        intro c
        have hc_mem : c ∈ Finset.univ.filter (fun c : Fin k => (UcovOf b cU c).card ≤ 4) := by
          rw [hall4]; exact Finset.mem_univ c
        exact (Finset.mem_filter.mp hc_mem).2
      · have h3 := hc_cnt 3
        have hrf : ((LU L b \ ∅) \ pairs.biUnion id).filter (fun a => (a ∩ U).card ≤ 3) =
            (LU L b \ ∅) \ pairs.biUnion id := Finset.filter_true_of_mem hR_U3
        change _ + (((LU L b \ ∅) \ pairs.biUnion id).filter (fun a => (a ∩ U).card ≤ 3)).card ≤
          (Finset.univ.filter (fun c : Fin k => (UcovOf b cU c).card ≤ 3)).card at h3
        change 2 ≤ (Finset.univ.filter (fun c : Fin k => (UcovOf b cU c).card ≤ 3)).card
        rw [hrf, hR_card4] at h3; omega
    · -- Case |LU| = 10 (K_5): Petersen 6 1-factors pigeonhole!
      have hcard10 : (LU L b).card = 10 := by omega
      have hall2 : ∀ a ∈ LU L b, (a ∩ U).card = 2 := by
        intro a ha; have h2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp ha).2; have h3 := hle3 a ha
        by_contra hne2
        have : a ∈ L3U := Finset.mem_filter.mpr ⟨ha, by omega⟩
        have := Finset.card_pos.mpr ⟨a, this⟩; omega
      exact u5_chi_le_6_K5 L b hb hlin hcov hu5 hcard10 hall2
theorem u5_color_ge6 {n : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu5 : (Finset.univ \ b).card = 5)
    (hb6 : 6 ≤ b.card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let LU : ∀ {m : ℕ}, Finset (Finset (Fin m)) → Finset (Fin m) → Finset (Finset (Fin m)) :=
    fun L b => (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)
  let bZero : ∀ {m : ℕ}, Finset (Finset (Fin m)) → Finset (Fin m) → Finset (Fin m) :=
    fun L b => b.filter (fun x => ∀ a ∈ LU L b, x ∉ a)
  let classOf : ∀ {m k : ℕ} {S : Finset (Finset (Fin m))}, (S → Fin k) → Fin k → Finset (Finset (Fin m)) :=
    fun {m k S} cU c => (S.attach.filter (fun A => cU A = c)).image Subtype.val
  let UcovOf : ∀ {m k : ℕ} {S : Finset (Finset (Fin m))}, Finset (Fin m) → (S → Fin k) → Fin k → Finset (Fin m) :=
    fun {m k S} b cU c => (classOf cU c).biUnion (fun a => a ∩ (Finset.univ \ b))
  obtain ⟨k, cU, hk6, hc_prop, hnonfull, _⟩ := u5_chi_le_6 L b hb hlin hcov hu5
  by_cases hlt : k + 1 ≤ b.card
  · exact E19NearBlock.color_of_small_outside L b hb hsize hlin hcov ∅ (Finset.empty_subset _)
      (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (Finset.notMem_empty _ h).elim)
      ⟨cU, hc_prop⟩ hlt
  · have hk_eq : k = b.card := by omega
    have h6 : k = 6 := by omega
    have hnf : ∀ c : Fin k, (UcovOf b cU c).card ≤ 4 := hnonfull.resolve_left (by omega)
    refine color_of_small_outside_eq L b hb hsize hlin hcov ∅ (Finset.empty_subset _)
      (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (Finset.notMem_empty _ h).elim)
      cU hc_prop hk_eq (by omega) ?_
    have hall : Finset.univ.filter (fun c : Fin k => (UcovOf b cU c).card < (Finset.univ \ b).card) = Finset.univ := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; have := hnf c; omega
    change (bZero L b).card ≤ (Finset.univ.filter (fun c : Fin k => (UcovOf b cU c).card < (Finset.univ \ b).card)).card
    rw [hall, Finset.card_univ, Fintype.card_fin, hk_eq]
    exact Finset.card_le_card (Finset.filter_subset _ _)
end E19SmallOutside

end

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1

open scoped Classical

/-- Complete linear spaces on 7, 8, or 9 points. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    (n = 7 ∨ n = 8 ∨ n = 9) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Complete linear spaces on 10 points with max block size at most 4 and a unique 4-block. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 10))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 10, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 4) →
    (L.filter fun b => b.card = 4).card = 1 →
    ∃ c : L → Fin 10, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Complete linear spaces on 10 points with max block size at most 6 and either at least
two 4-blocks or a block of size 5 or 6. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 10))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 10, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 6) →
    (((∀ b ∈ L, b.card ≤ 4) ∧ 2 ≤ (L.filter fun b => b.card = 4).card) ∨
      ∃ b ∈ L, 5 ≤ b.card) →
    ∃ c : L → Fin 10, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Complete linear spaces on 11 or 12 points with maximum block size leaving exactly 6 points outside. -/
def H4 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    ((n = 11 ∧ ∃ b ∈ L, (∀ a ∈ L, a.card ≤ b.card) ∧ b.card = 5) ∨
     (n = 12 ∧ ∃ b ∈ L, (∀ a ∈ L, a.card ≤ b.card) ∧ b.card = 6)) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 n L hn12 hsize hlin hcov _ ⟨b, hb, hmax, hlo, hhi, hb3, hb8, _⟩
  have hbu : b.card + (Finset.univ \ b).card = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have hu_eq : (Finset.univ \ b).card = n - b.card := by omega
  by_cases hn9 : n ≤ 9
  · exact h1 n L (by omega) hsize hlin hcov
  · by_cases hn10 : n = 10
    · subst hn10
      have hle6 : ∀ a ∈ L, a.card ≤ 6 := fun a ha => (hmax a ha).trans (by omega)
      by_cases hb5 : 5 ≤ b.card
      · exact h3 L hsize hlin hcov hle6 (Or.inr ⟨b, hb, hb5⟩)
      · have hb4 : b.card = 4 := by omega
        have hle4 : ∀ a ∈ L, a.card ≤ 4 := fun a ha => (hmax a ha).trans (le_of_eq hb4)
        have hpos4 : 1 ≤ (L.filter fun a => a.card = 4).card :=
          Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hb4⟩⟩
        by_cases h4one : (L.filter fun a => a.card = 4).card = 1
        · exact h2 L hsize hlin hcov hle4 h4one
        · exact h3 L hsize hlin hcov hle6 (Or.inl ⟨hle4, by omega⟩)
    · by_cases hu4 : (Finset.univ \ b).card = 4
      · exact E19NearBlock.color_by_u_bound L b hb hsize hlin hcov (D := 5)
          (fun s hs2 hsu => by rw [hu4] at hsu ⊢; interval_cases s <;> omega) (by omega)
      · by_cases hu5 : (Finset.univ \ b).card = 5
        · exact E19SmallOutside.u5_color_ge6 L b hb hsize hlin hcov hu5 (by omega)
        · have hu6 : (Finset.univ \ b).card = 6 := by omega
          by_cases hn11 : n = 11
          · exact h4 n L (Or.inl ⟨hn11, b, hb, hmax, by omega⟩) hsize hlin hcov
          · exact h4 n L (Or.inr ⟨by omega, b, hb, hmax, by omega⟩) hsize hlin hcov

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1
