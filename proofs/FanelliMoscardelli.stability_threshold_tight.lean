import FormalConjectures.Paper.ApproximatelyStableMatching
import Mathlib.Tactic

/-!
# Odd-market stability threshold (Fanelli–Moscardelli)

Proves `Roommates.stabilityThreshold (2 * m + 1) ≤ m` for every `m ≥ 3` via maximal mutual-top
matchings, local repairs, and a double-counting rigidity argument, refuting the eventual
equality `stabilityThreshold N = (N + 1) / 2`.
-/

namespace FMShort

open Roommates Finset
open scoped Classical

private def Pairs {V : Type*} (S : Finset V) (E : V → V → Prop) : Prop :=
  ∃ f : V → V, ∀ i ∈ S, f i ∈ S ∧ f (f i) = i ∧ E i (f i)

private lemma Pairs.empty {V : Type*} {E : V → V → Prop} : Pairs (∅ : Finset V) E := ⟨id, by simp⟩
private lemma Pairs.single {V : Type*} {E : V → V → Prop} {a : V} (h : E a a) : Pairs {a} E := ⟨id, by simpa using h⟩
private lemma Pairs.pair {V : Type*} [DecidableEq V] {E : V → V → Prop} {a b : V} (h : E a b) (h' : E b a) : Pairs {a, b} E :=
  ⟨Equiv.swap a b, by simp [h, h']⟩
private lemma Pairs.mono {V : Type*} {S : Finset V} {E D : V → V → Prop} (h : Pairs S E)
    (hd : ∀ i ∈ S, ∀ j ∈ S, E i j → D i j) : Pairs S D :=
  let ⟨f, hf⟩ := h; ⟨f, fun i hi => ⟨(hf i hi).1, (hf i hi).2.1, hd i hi _ (hf i hi).1 (hf i hi).2.2⟩⟩
private lemma Pairs.union {V : Type*} [DecidableEq V] {S T : Finset V} {E : V → V → Prop}
    (hs : Pairs S E) (ht : Pairs T E) (hd : Disjoint S T) : Pairs (S ∪ T) E := by
  obtain ⟨f, hf⟩ := hs; obtain ⟨g, hg⟩ := ht; rw [disjoint_left] at hd
  refine ⟨fun i => if i ∈ S then f i else g i, fun i hi => ?_⟩
  rcases mem_union.mp hi with hi | hi
  · simpa [hi, (hf _ hi).1] using (hf i hi).2
  · have h1 : i ∉ S := fun h => hd h hi
    have h2 : g i ∉ S := fun h => hd h (hg i hi).1
    simp [h1, h2, (hg i hi).1, (hg i hi).2]

private lemma Pairs.card_even {V : Type*} {S : Finset V} {E : V → V → Prop}
    (h : Pairs S E) (hirr : ∀ i ∈ S, ¬ E i i) : Even S.card := by
  obtain ⟨f, hf⟩ := h
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    obtain ⟨hb, hba, he⟩ := hf a ha
    have hab : f a ≠ a := fun hh => hirr a ha (by simpa only [hh] using he)
    let T := (S.erase a).erase (f a)
    have hsub : T ⊆ S := (erase_subset ..).trans (erase_subset ..)
    have hlt : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => by have : a ∈ T := h ▸ ha; simp [T] at this⟩
    obtain ⟨k, hk⟩ := ih T hlt (fun i hi => hirr i (hsub hi)) fun i hi => by
      obtain ⟨hfi, hii, hei⟩ := hf i (hsub hi)
      refine ⟨?_, hii, hei⟩; simp only [T, mem_erase] at hi ⊢; grind
    have := card_erase_add_one ha; have := card_erase_add_one (mem_erase.mpr ⟨hab, hb⟩)
    exact ⟨k + 1, by dsimp [T] at hk; omega⟩

private lemma Pairs.of_even {V : Type*} [DecidableEq V] {S : Finset V} (h : Even S.card) : Pairs S (· ≠ ·) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact empty
    obtain ⟨k, hk⟩ := h; have h₁ := card_erase_add_one ha
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (S.erase a).card by omega)
    let T := (S.erase a).erase b; have h₂ := card_erase_add_one hb
    have ht := ih T ((erase_ssubset hb).trans (erase_ssubset ha)) ⟨k - 1, by dsimp [T]; omega⟩
    have hba := (mem_erase.mp hb).1
    rw [show S = T ∪ {a, b} by ext i; simp [T]; grind]
    exact ht.union (pair hba.symm hba) (by simp [disjoint_right, T])

private lemma force_pair {V : Type*} [DecidableEq V] {S : Finset V} (hc : Even S.card)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : Pairs S fun i j => i ≠ j ∧ (i = a → j = b) := by
  let T := (S.erase a).erase b; have hb' := mem_erase.mpr ⟨hab.symm, hb⟩
  have ht : Even T.card := by
    obtain ⟨k, hk⟩ := hc; have := card_erase_add_one ha; have := card_erase_add_one hb'
    exact ⟨k - 1, by dsimp [T]; omega⟩
  rw [show S = T ∪ {a, b} by ext; simp [T]; grind]
  exact ((Pairs.of_even ht).mono (by simp [T]; grind)).union
    (Pairs.pair (by simp [hab]) (by simp [hab.symm])) (by simp [disjoint_right, T])

private abbrev Ag (m : ℕ) := Fin (2 * m + 1)
private abbrev Mkt (m : ℕ) := CompleteProfile (2 * m + 1)

section Market
variable {m : ℕ} (p : Mkt m)

private abbrev rk (i j : Ag m) : ℕ := p.partnerRank i j
private def ch (i : Ag m) (k : Fin (2 * m + 1)) : Ag m := (p.rank i).symm k
private def mid (i : Ag m) : Ag m := ch p i ⟨m, by omega⟩
private def fst (i : Ag m) : Ag m := ch p i 0
private def Edge (i j : Ag m) : Prop := rk p i j ≤ m ∧ rk p j i ≤ m
private def Solved : Prop := ∃ μ : Matching (Ag m), IsKStable ⊤ p.partnerRank m μ

private lemma rk_mid (i : Ag m) : rk p i (mid p i) = m + 1 := by simp [rk, mid, ch, CompleteProfile.partnerRank]
private lemma rk_fst (i : Ag m) : rk p i (fst p i) = 1 := by simp [rk, fst, ch, CompleteProfile.partnerRank]
private lemma rk_inj (i : Ag m) : Function.Injective (rk p i) := fun _ _ h => (p.rank i).injective (Fin.ext (Nat.succ.inj h))
private lemma rk_pos (i j : Ag m) : 0 < rk p i j := Nat.zero_lt_succ _
private lemma rk_other {i j : Ag m} (h : j ≠ i) : rk p i j ≤ 2 * m := by
  have := p.partnerRank_le i j
  have hn : rk p i j ≠ rk p i i := fun e => h (rk_inj p i e)
  simp only [rk, CompleteProfile.partnerRank_self] at hn; dsimp only [rk] at *; omega
private lemma mid_ne (hm : 0 < m) (i : Ag m) : mid p i ≠ i := fun h => by
  have := rk_mid p i; rw [h] at this; simp only [rk, CompleteProfile.partnerRank_self] at this; omega
private lemma edge_irrefl (i : Ag m) : ¬ Edge p i i := by simp [Edge, rk]; omega

private lemma criterion {D : Ag m → Ag m → Prop} {u : Ag m} (h : Pairs univ D)
    (hs : ∀ i, D i i → i = u)
    (hg : ∀ i j k l, Edge p i j → D i k → D j l → rk p i k < rk p i j + m ∨ rk p j l < rk p j i + m)
    (hx : ∀ l, D (mid p u) l → rk p (mid p u) l < rk p (mid p u) u + m) : Solved p := by
  obtain ⟨f, hf⟩ := h
  have hinv : Function.Involutive f := fun i => (hf i (mem_univ i)).2.1
  let μ : Matching (Ag m) := ⟨hinv.toPerm f, hinv⟩
  have hμ : ∀ i, D i (μ.val i) := fun i => (hf i (mem_univ i)).2.2
  refine ⟨μ, fun i => if hi : μ.val i = i then Or.inl hi else Or.inr ((SimpleGraph.top_adj ..).mpr (Ne.symm hi)), ?_⟩
  intro i j ⟨_, _, hi, hj⟩
  have hm₁ := p.partnerRank_le i (μ.val i); have hm₂ := p.partnerRank_le j (μ.val j)
  by_cases he : Edge p i j
  · rcases hg i j _ _ he (hμ _) (hμ _) with h | h <;> (dsimp only [rk] at *; omega)
  have extra : ∀ a b, m < rk p a b → rk p a b + m ≤ rk p a (μ.val a) → a = u ∧ b = mid p u := fun a b hgt hbl => by
    have := p.partnerRank_le a (μ.val a)
    have heq : μ.val a = a := by by_contra hn; have := rk_other p hn; dsimp only [rk] at *; omega
    have hau := hs a (by simpa only [heq] using hμ a); subst a
    exact ⟨rfl, rk_inj p _ (by rw [rk_mid]; dsimp only [rk] at *; omega)⟩
  unfold Edge at he; push Not at he
  by_cases hi' : m < rk p i j
  · obtain ⟨rfl, rfl⟩ := extra i j hi' hi; have := hx _ (hμ _); dsimp only [rk] at *; omega
  · obtain ⟨rfl, rfl⟩ := extra j i (he (by omega)) hj; have := hx _ (hμ _); dsimp only [rk] at *; omega

private lemma card_choices (i : Ag m) {k : ℕ} (hk : k ≤ 2 * m + 1) :
    (univ.filter fun j => rk p i j ≤ k).card = k := by
  let e : {j : Ag m // rk p i j ≤ k} ≃ Fin k :=
    ⟨fun j => ⟨(p.rank i j).val, j.property⟩,
     fun t => ⟨ch p i ⟨t.val, lt_of_lt_of_le t.isLt hk⟩, by simp [rk, ch, CompleteProfile.partnerRank]⟩,
     fun j => by simp [ch], fun t => by simp [ch]⟩
  simpa [Fintype.card_subtype] using Fintype.card_congr e

private structure Packed (W : Finset (Ag m)) : Prop where
  cover : Pairs Wᶜ (Edge p)
  indep : ∀ i ∈ W, ∀ j ∈ W, ¬ Edge p i j

private lemma Packed.even_erase {p : Mkt m} {W : Finset (Ag m)} (h : Packed p W) {u : Ag m} (hu : u ∈ W) :
    Even (W.erase u).card := by
  obtain ⟨k, hk⟩ := h.cover.card_even fun i _ => edge_irrefl p i
  have hc := card_compl_add_card W; simp only [Fintype.card_fin] at hc
  have := card_erase_add_one hu; exact ⟨m - k, by omega⟩

private lemma Packed.obstruction {p : Mkt m} {W : Finset (Ag m)} (h : Packed p W) (hm : 0 < m) (bad : ¬ Solved p)
    {u : Ag m} (hu : u ∈ W) {B : Ag m → Ag m → Prop} (fill : Pairs (W.erase u) B) (hne : ∀ i ∈ W.erase u, ¬ B i i) :
    mid p u ∈ W.erase u ∧ ∃ b ∈ W.erase u, B (mid p u) b ∧ rk p (mid p u) u + m ≤ rk p (mid p u) b := by
  let D i j := (i ∉ W ∧ Edge p i j) ∨ (i = u ∧ j = u) ∨ (i ∈ W.erase u ∧ j ∈ W.erase u ∧ B i j)
  have h₁ : Pairs Wᶜ D := h.cover.mono (by simp [D]; grind)
  have h₂ : Pairs {u} D := Pairs.single (by simp [D])
  have h₃ : Pairs (W.erase u) D := fill.mono (by simp [D]; grind)
  have hall : Wᶜ ∪ {u} ∪ W.erase u = univ := by ext; simp; grind
  have hp : Pairs univ D := hall ▸ (h₁.union h₂ (by simpa using hu)).union h₃ (by simp [disjoint_left]; grind)
  by_contra hno; apply bad; refine criterion p (u := u) hp ?_ ?_ ?_
  · intro i hi; have := edge_irrefl p i; simp only [D] at hi; grind
  · intro i j k l he hik hjl
    have hind := h.indep i; have := rk_pos p i j; have := rk_pos p j i
    simp only [D, mem_erase, Edge] at hik hjl
    by_cases hi : i ∈ W
    · have : j ∉ W := fun hj => hind hi j hj he; grind
    · grind
  · intro l hl; have := mid_ne p hm u; have := rk_pos p (mid p u) u; simp only [D, Edge] at hl; grind

private structure Cycles (W : Finset (Ag m)) : Prop where
  mid_mem : ∀ u ∈ W, mid p u ∈ W
  fst_mid : ∀ u ∈ W, fst p (mid p u) = u
  fst_mem : ∀ u ∈ W, fst p u ∈ W
  mid_fst : ∀ u ∈ W, mid p (fst p u) = u
  other : ∀ u ∈ W, ∀ v ∈ W, v ≠ fst p u → m < rk p u v

private lemma Packed.cycles {p : Mkt m} {W : Finset (Ag m)} (h : Packed p W) (hm : 0 < m) (bad : ¬ Solved p) :
    Cycles p W := by
  have H (u : Ag m) (hu : u ∈ W) : mid p u ∈ W ∧ rk p (mid p u) u ≤ m ∧
      ∀ v ∈ W, v ≠ u → v ≠ mid p u → rk p (mid p u) u + m ≤ rk p (mid p u) v := by
    have hc := h.even_erase hu
    obtain ⟨hx, b, _, hxb, hbd⟩ := h.obstruction hm bad hu (Pairs.of_even hc) (by simp)
    refine ⟨(mem_erase.mp hx).2, by have := rk_other p hxb.symm; omega, fun v hv hvu hvx => ?_⟩
    obtain ⟨_, z, _, hz, hb⟩ := h.obstruction hm bad hu (force_pair hc hx (mem_erase.mpr ⟨hvu, hv⟩) hvx.symm) (by simp)
    simpa only [hz.2 rfl] using hb
  have inv (u : Ag m) (hu : u ∈ W) : fst p (mid p u) = u := by
    have hu' := H u hu; have huu := H _ hu'.1
    have hne : mid p (mid p u) ≠ u := fun he => by have := huu.2.1; rw [he, rk_mid] at this; omega
    have hh := hu'.2.2 _ huu.1 hne (mid_ne p hm _); rw [rk_mid] at hh
    apply rk_inj p _; rw [rk_fst]; have := rk_pos p (mid p u) u; omega
  have onto (v : Ag m) (hv : v ∈ W) : ∃ u ∈ W, mid p u = v := by
    have inj : Function.Injective (fun u : ↥W => (⟨mid p u, (H _ u.2).1⟩ : ↥W)) := fun a b eq =>
      Subtype.ext (by simpa only [inv _ a.2, inv _ b.2] using congrArg (fst p) (congrArg Subtype.val eq))
    obtain ⟨u, e⟩ := Finite.surjective_of_injective inj ⟨v, hv⟩
    exact ⟨u, u.2, congrArg Subtype.val e⟩
  refine ⟨fun u hu => (H _ hu).1, inv, fun v hv => ?_, fun v hv => ?_, fun v hv a ha hne => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := onto _ hv; rwa [inv _ hu]
  · obtain ⟨u, hu, rfl⟩ := onto _ hv; rw [inv _ hu]
  · obtain ⟨u, hu, rfl⟩ := onto _ hv; rw [inv _ hu] at hne
    by_cases he : a = mid p u
    · subst a; simp [rk]; omega
    · have := (H _ hu).2.2 a ha hne he; have := rk_pos p (mid p u) u; omega

private lemma extend {p : Mkt m} {S : Finset (Ag m)} (h : Pairs S (Edge p)) :
    ∃ T : Finset (Ag m), Disjoint S T ∧ Pairs T (Edge p) ∧ Packed p (S ∪ T)ᶜ := by
  let A := univ.filter fun T : Finset (Ag m) => Disjoint S T ∧ Pairs T (Edge p)
  obtain ⟨T, hT, hmax⟩ := exists_max_image A card ⟨∅, by simp [A, Pairs.empty]⟩
  obtain ⟨hd, ht⟩ := (mem_filter.mp hT).2
  refine ⟨T, hd, ht, ⟨by simpa using h.union ht hd, fun a ha b hb he => ?_⟩⟩
  simp only [mem_compl, mem_union, not_or] at ha hb
  have hU : T ∪ {a, b} ∈ A := mem_filter.mpr ⟨mem_univ _,
    disjoint_union_right.mpr ⟨hd, by simp [disjoint_right, ha, hb]⟩,
    ht.union (Pairs.pair he he.symm) (by simp [disjoint_right, ha, hb])⟩
  have hlt : T ⊂ T ∪ {a, b} := Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun eq => ha.2 (eq ▸ by simp)⟩
  exact not_lt_of_ge (hmax _ hU) (card_lt_card hlt)

private lemma Packed.isolated {p : Mkt m} {W : Finset (Ag m)} (h : Packed p W) (hm : 0 < m)
    (bad : ¬ Solved p) {w : Ag m} (hw : w ∈ W) (y : Ag m) : ¬ Edge p w y := fun hwy => by
  have hy : y ∉ W := fun hy => h.indep _ hw _ hy hwy
  obtain ⟨g, hg⟩ := h.cover; let z := g y
  obtain ⟨hz, hzy, hyz⟩ := hg y (mem_compl.mpr hy)
  let R := Wᶜ \ {y, z}
  have hr : Pairs R (Edge p) := ⟨g, fun i hi => by
    obtain ⟨hi', hne⟩ := mem_sdiff.mp hi; obtain ⟨hgi, hii, hei⟩ := hg i hi'
    refine ⟨mem_sdiff.mpr ⟨hgi, ?_⟩, hii, hei⟩
    simp only [mem_insert, mem_singleton] at hne ⊢
    change g z = y at hzy; have : g y = z := rfl; grind⟩
  let S := R ∪ {w, y}
  have hS : Pairs S (Edge p) := hr.union (Pairs.pair hwy hwy.symm) (by simp [disjoint_right, R, hw])
  obtain ⟨T, hd, ⟨t, ht⟩, hp⟩ := extend hS
  have cy := h.cycles hm bad; have cy' := hp.cycles hm bad
  let a := fst p w; let b := fst p a
  have ha := cy.fst_mem w hw; have hb := cy.fst_mem a ha
  have hxa := cy.mid_fst w hw; have hxb := cy.mid_fst a ha
  have haw : a ≠ w := fun e => mid_ne p hm a (hxa.trans e.symm)
  have hba : b ≠ a := fun e => mid_ne p hm b (hxb.trans e.symm)
  have hbw : b ≠ w := fun he => by have := rk_fst p a; change rk p a b = 1 at this; rw [he, ← hxa, rk_mid] at this; omega
  have back : ∀ v, mid p v ∈ S ∪ T → v ∈ S ∪ T := fun v hv => by
    by_contra hn; exact (mem_compl.mp (cy'.mid_mem _ (mem_compl.mpr hn))) hv
  have hat : a ∈ T := by have := back a (hxa ▸ by simp [S]); simp [S, R, haw] at this; grind
  have hbt : b ∈ T := by have := back b (hxb ▸ mem_union_right S hat); simp [S, R, hbw] at this; grind
  have onlyZ : ∀ v ∈ W, v ∈ T → t v = z := fun v hv hvt => by
    obtain ⟨htv, _, he⟩ := ht v hvt
    have h₁ : t v ∉ W := fun hmem => h.indep v hv _ hmem he
    have h₂ : t v ∉ S := fun hmem => disjoint_left.mp hd hmem htv
    simp [S, R, h₁] at h₂; tauto
  have h₁ := (ht a hat).2.1; have h₂ := (ht b hbt).2.1
  rw [onlyZ a ha hat] at h₁; rw [onlyZ b hb hbt] at h₂
  exact hba (h₂.symm.trans h₁)

private noncomputable def active : Finset (Ag m) := univ.filter fun i => ∃ j, Edge p i j
@[simp] private lemma mem_active {p : Mkt m} {i : Ag m} : i ∈ active p ↔ ∃ j, Edge p i j := by simp [active]

private lemma packed_compl {p : Mkt m} {W : Finset (Ag m)} (h : Packed p W) (hm : 0 < m) (bad : ¬ Solved p) :
    Wᶜ = active p := by
  obtain ⟨g, hg⟩ := h.cover; ext i; simp only [mem_compl, mem_active]
  exact ⟨fun hn => ⟨g i, (hg _ (mem_compl.mpr hn)).2.2⟩, fun ⟨y, he⟩ hi => h.isolated hm bad hi y he⟩

private lemma residual_packed {p : Mkt m} (hm : 0 < m) (bad : ¬ Solved p) : Packed p (active p)ᶜ := by
  obtain ⟨T, _, _, hp⟩ := extend (p := p) Pairs.empty
  rwa [← packed_compl hp hm bad, compl_compl]

private lemma residual_extend {p : Mkt m} (hm : 0 < m) (bad : ¬ Solved p) {S : Finset (Ag m)} (hs : Pairs S (Edge p)) :
    Pairs (active p \ S) (Edge p) := by
  obtain ⟨T, hd, hT, hp⟩ := extend hs
  have eq := packed_compl hp hm bad; rw [compl_compl] at eq
  have : (S ∪ T) \ S = T := by ext; simp only [mem_sdiff, mem_union]; have := disjoint_left.mp hd; grind
  rwa [← eq, this]

private structure Frame (p : Mkt m) where
  g : Ag m → Ag m
  inv : ∀ i, g (g i) = i
  adj : ∀ i ∈ active p, Edge p i (g i)
  finish : ∀ {S : Finset (Ag m)}, Pairs S (Edge p) → Pairs (active p \ S) (Edge p)

private lemma mkFrame {p : Mkt m} (hm : 0 < m) (bad : ¬ Solved p) : Nonempty (Frame p) := by
  have h := residual_extend hm bad (S := ∅) (p := p) Pairs.empty; rw [sdiff_empty] at h
  obtain ⟨g, hg⟩ := h
  refine ⟨⟨fun i => if i ∈ active p then g i else i, fun i => ?_, fun i hi => by simpa [hi] using (hg i hi).2.2,
    residual_extend hm bad⟩⟩
  by_cases hi : i ∈ active p <;> simp [hi, fun h : i ∈ active p => (hg i h).1, fun h : i ∈ active p => (hg i h).2.1]

private lemma isolate_count {p : Mkt m} (hm : 0 < m) (bad : ¬ Solved p) : 3 ≤ (active p)ᶜ.card := by
  have hp := residual_packed hm bad; have hc := hp.cycles hm bad
  obtain ⟨k, hk⟩ := (compl_compl (active p) ▸ hp.cover.card_even fun i _ => edge_irrefl p i : Even (active p).card)
  have hcard := card_compl_add_card (active p); simp only [Fintype.card_fin] at hcard
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (active p)ᶜ.card by omega)
  have h₁ := hc.fst_mem w hw; have h₂ := hc.mid_mem w hw; have h₃ := mid_ne p hm w
  have h₄ : fst p w ≠ w := fun h => by have := rk_fst p w; rw [h] at this; simp only [rk, CompleteProfile.partnerRank_self] at this; omega
  have h₅ : fst p w ≠ mid p w := fun h => by have := rk_fst p w; rw [h, rk_mid] at this; omega
  have hsub : ({w, fst p w, mid p w} : Finset (Ag m)) ⊆ (active p)ᶜ := by intro a; simp only [mem_insert, mem_singleton]; grind
  simpa [card_insert_of_notMem, Ne.symm h₄, Ne.symm h₃, h₅] using card_le_card hsub

private lemma other_isolate {p : Mkt m} (hm : 0 < m) (bad : ¬ Solved p) (z : Ag m) : ∃ w ∈ (active p)ᶜ, w ≠ z := by
  by_contra! hn
  have hcard := card_le_card (show (active p)ᶜ ⊆ {z} by simpa only [subset_iff, mem_singleton] using hn)
  have := isolate_count hm bad; simp only [card_singleton] at hcard; omega

private lemma active_nonempty {p : Mkt m} (hm : 3 ≤ m) (bad : ¬ Solved p) : (active p).Nonempty := by
  have cy := (residual_packed (by omega : 0 < m) bad).cycles (by omega) bad
  by_contra hn; have hall : ∀ v : Ag m, v ∈ (active p)ᶜ := by simp [not_nonempty_iff_eq_empty.mp hn]
  have hsub : univ.filter (fun j => rk p 0 j ≤ m) ⊆ {fst p 0} := fun j hj => by
    have h1 := cy.other 0 (hall _) j (hall _); have h2 := (mem_filter.mp hj).2
    simp only [mem_singleton]; by_contra hne; have := h1 hne; omega
  have := card_le_card hsub; rw [card_choices p 0 (by omega), card_singleton] at this; omega

private lemma local_failure {p : Mkt m} (hm : 0 < m) (bad : ¬ Solved p)
    {s w : Ag m} {K : Finset (Ag m)} {D : Ag m → Ag m → Prop} (hs : s ∈ active p) (hw : w ∈ (active p)ᶜ)
    (hK : K ⊆ active p) (cover : Pairs (active p \ K) (Edge p)) (repair : Pairs (insert w K) D)
    (single : ∀ i, D i i → i = s)
    (safe : ∀ i j a b, Edge p i j → D i a → D j b → rk p i a < rk p i j + m ∨ rk p j b < rk p j i + m) :
    ∃ a, D (mid p s) a ∧ rk p (mid p s) s + m ≤ rk p (mid p s) a := by
  have fill : Pairs ((active p)ᶜ.erase w) fun i j => i ≠ j ∧ (i = mid p s → rk p i j < rk p i s + m) := by
    have hp := residual_packed hm bad; have cy := hp.cycles hm bad; have even := hp.even_erase hw
    by_cases hxs : mid p s ∈ (active p)ᶜ.erase w
    · obtain ⟨_, hi⟩ := mem_erase.mp hxs
      have hfs : fst p (mid p s) ≠ s := by have := mem_compl.mp (cy.fst_mem _ hi); grind
      have hr : 1 < rk p (mid p s) s := by
        have := rk_fst p (mid p s); have := rk_pos p (mid p s) s
        have : rk p (mid p s) (fst p (mid p s)) ≠ rk p (mid p s) s := fun e => hfs (rk_inj p _ e); omega
      have hh : ∃ a ∈ (active p)ᶜ.erase w, mid p s ≠ a ∧ rk p (mid p s) a < rk p (mid p s) s + m := by
        by_cases he : fst p (mid p s) = w
        · refine ⟨mid p (mid p s), mem_erase.mpr ⟨fun e => by have := rk_mid p (mid p s); rw [e, ← he, rk_fst] at this; omega,
            cy.mid_mem _ hi⟩, (mid_ne p hm _).symm, by rw [rk_mid]; omega⟩
        · refine ⟨fst p (mid p s), mem_erase.mpr ⟨he, cy.fst_mem _ hi⟩,
            fun e => by have := rk_fst p (mid p s); rw [← e] at this; simp only [rk, CompleteProfile.partnerRank_self] at this; omega,
            by rw [rk_fst]; omega⟩
      obtain ⟨a, ha, hne', har⟩ := hh
      exact (force_pair even hxs ha hne').mono fun i _ j _ hij => ⟨hij.1, fun e => by subst i; rwa [hij.2 rfl]⟩
    · exact (Pairs.of_even even).mono fun i hi _ _ hij => ⟨hij, fun eq => (hxs (eq ▸ hi)).elim⟩
  let R i j := (i ∈ active p \ K ∧ Edge p i j) ∨ D i j ∨
    (i ∈ (active p)ᶜ.erase w ∧ i ≠ j ∧ (i = mid p s → rk p i j < rk p i s + m))
  have hw' := mem_compl.mp hw
  have eq : ((active p \ K) ∪ insert w K) ∪ (active p)ᶜ.erase w = univ := by
    ext i; simp only [mem_union, mem_sdiff, mem_insert, mem_erase, mem_compl, mem_univ, iff_true]; grind
  have h₁₂ : Disjoint (active p \ K) (insert w K) := by simp only [disjoint_left, mem_sdiff, mem_insert]; grind
  have h₁₂₃ : Disjoint ((active p \ K) ∪ insert w K) ((active p)ᶜ.erase w) := by
    simp only [disjoint_left, mem_sdiff, mem_union, mem_insert, mem_erase, mem_compl]
    have := fun i (hi : i ∈ K) => hK hi; grind
  by_contra hn; apply bad
  refine criterion p (D := R) (u := s) (eq ▸ ((cover.mono fun i hi j _ he => Or.inl ⟨hi, he⟩).union
    (repair.mono fun _ _ _ _ hd => Or.inr (Or.inl hd)) h₁₂).union
    (fill.mono fun i hi _ _ hd => Or.inr (Or.inr ⟨hi, hd⟩)) h₁₂₃) ?_ ?_ ?_
  · intro i hi; have := edge_irrefl p i; simp only [R] at hi; grind
  · intro i j a b he hir hjr
    have hi := mem_active.mpr ⟨j, he⟩; have hj := mem_active.mpr ⟨i, he.symm⟩
    have := rk_pos p i j; have := rk_pos p j i
    simp only [R, mem_erase, mem_compl] at hir hjr
    rcases hir with ⟨_, hh⟩ | hh | hh
    · exact Or.inl (by have := hh.1; omega)
    · rcases hjr with ⟨_, hh'⟩ | hh' | hh'
      · exact Or.inr (by have := hh'.1; omega)
      · exact safe _ _ _ _ he hh hh'
      · exact (hh'.1.2 hj).elim
    · exact (hh.1.2 hi).elim
  · intro a ha; have := rk_pos p (mid p s) s
    rcases ha with ⟨_, hh⟩ | hh | hh
    · have := hh.1; omega
    · by_contra hge; exact hn ⟨a, hh, by omega⟩
    · exact hh.2.2 rfl

private lemma repair_one {p : Mkt m} (hm : 0 < m) (bad : ¬ Solved p) {u y w : Ag m} (he : Edge p u y)
    (hw : w ∈ (active p)ᶜ) (hclose : rk p y w < rk p y u + m) :
    mid p u = w ∧ rk p w u + m ≤ rk p w y := by
  have hu := mem_active.mpr ⟨y, he⟩; have hy := mem_active.mpr ⟨u, he.symm⟩; have hw' := mem_compl.mp hw
  have huy : u ≠ y := fun e => edge_irrefl p y (e ▸ he)
  let D i j := (i = u ∧ j = u) ∨ (i = y ∧ j = w) ∨ (i = w ∧ j = y)
  let K : Finset (Ag m) := {u, y}
  have hr : Pairs (insert w K) D := by
    rw [show insert w K = {u} ∪ ({y, w} : Finset (Ag m)) by ext; simp [K]; tauto]
    exact (Pairs.single (a := u) (by simp [D])).union (Pairs.pair (a := y) (b := w) (by simp [D]) (by simp [D])) (by simp; grind)
  obtain ⟨a, ha, hblock⟩ := local_failure hm bad hu hw (by intro i; simp only [mem_insert, mem_singleton]; grind)
    (residual_extend hm bad (Pairs.pair he he.symm)) hr (by simp [D]; grind) fun i j a b hij hi hj => by
      have := mem_active.mpr ⟨j, hij⟩; have := mem_active.mpr ⟨i, hij.symm⟩
      have : i ≠ j := fun e => edge_irrefl p j (e ▸ hij)
      simp only [D] at hi hj; grind
  have := mid_ne p hm u
  have hxy : mid p u ≠ y := fun e => by have := he.1; rw [← e, rk_mid] at this; omega
  simp only [D] at ha; grind

private lemma exists_worst {p : Mkt m} {i : Ag m} (hi : i ∈ active p) :
    ∃ u, Edge p i u ∧ ∀ v, Edge p i v → rk p i v ≤ rk p i u := by
  obtain ⟨v, hv⟩ := mem_active.mp hi
  obtain ⟨u, hu, hd⟩ := exists_max_image (univ.filter (Edge p i)) (rk p i) ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  exact ⟨u, (mem_filter.mp hu).2, fun a ha => hd _ (mem_filter.mpr ⟨mem_univ _, ha⟩)⟩

private noncomputable def worst (i : Ag m) := if h : i ∈ active p then (exists_worst h).choose else i
private noncomputable def deg (i : Ag m) := rk p i (worst p i)
private lemma worst_edge {p : Mkt m} {i : Ag m} (hi : i ∈ active p) : Edge p i (worst p i) := by
  simpa only [worst, dif_pos hi] using (exists_worst hi).choose_spec.1
private lemma le_deg {p : Mkt m} {i v : Ag m} (he : Edge p i v) : rk p i v ≤ deg p i := by
  have hi := mem_active.mpr ⟨_, he⟩; simpa only [deg, worst, dif_pos hi] using (exists_worst hi).choose_spec.2 v he
private def Accept (i j : Ag m) := rk p i j < deg p i + m

section FrameSec
variable {p} (F : Frame p)

private lemma g_mem {i : Ag m} (hi : i ∈ active p) : F.g i ∈ active p := mem_active.mpr ⟨i, (F.adj _ hi).symm⟩
private lemma g_ne {i : Ag m} (hi : i ∈ active p) : F.g i ≠ i := fun eq => by
  have h := F.adj i hi; rw [eq] at h; exact edge_irrefl p i h

private lemma close {S : Finset (Ag m)} {a b : Ag m} (ha : a ∈ S) (hb : b ∈ S) (hS : S ⊆ active p)
    (hg : ∀ i ∈ S, F.g i ∈ S) (hp : Pairs (S \ {a, b}) (Edge p)) : Edge p a b := by
  have hr : Pairs (active p \ S) (Edge p) := ⟨F.g, fun i hi => by
    obtain ⟨hij, his⟩ := mem_sdiff.mp hi
    exact ⟨mem_sdiff.mpr ⟨g_mem F hij, fun h => his (F.inv i ▸ hg _ h)⟩, F.inv i, F.adj _ hij⟩⟩
  have h := F.finish (hr.union hp (by simp [disjoint_left]; grind))
  rw [show active p \ ((active p \ S) ∪ (S \ {a, b})) = {a, b} by
    ext i; simp only [mem_sdiff, mem_union, mem_insert, mem_singleton]; have := hS ha; have := hS hb; grind] at h
  obtain ⟨t, ht⟩ := h; obtain ⟨ht', _, he⟩ := ht a (by simp)
  rcases mem_insert.mp ht' with e | e
  · exact (edge_irrefl p a (by rwa [e] at he)).elim
  · rw [mem_singleton.mp e] at he; exact he

private lemma flip {a b : Ag m} (he : Edge p a b) : Edge p (F.g a) (F.g b) := by
  have ha := mem_active.mpr ⟨b, he⟩; have hb := mem_active.mpr ⟨a, he.symm⟩
  have hab : a ≠ b := fun e => edge_irrefl p b (e ▸ he)
  by_cases h : F.g a = b
  · rw [← h, F.inv, h]; exact he.symm
  have := g_ne F ha; have := g_ne F hb
  have hn : F.g b ≠ a := fun e => h ((congrArg F.g e).symm.trans (F.inv b))
  let S : Finset (Ag m) := {a, F.g a, b, F.g b}
  have eq : S \ {F.g a, F.g b} = {a, b} := by ext; simp [S]; grind
  refine close F (S := S) (by simp [S]) (by simp [S])
    (by have := g_mem F ha; have := g_mem F hb; intro i; simp only [S, mem_insert, mem_singleton]; grind)
    (by simp [S, F.inv]) (eq ▸ Pairs.pair he he.symm)

private def Rel (a b : Ag m) := Edge p a b ∨ Edge p a (F.g b)
private lemma rel_self {a : Ag m} (ha : a ∈ active p) : Rel F a a := Or.inr (F.adj a ha)
private lemma rel_symm {a b : Ag m} (h : Rel F a b) : Rel F b a :=
  h.elim (fun h => Or.inl h.symm) fun h => Or.inr (by have h' := (flip F h).symm; rwa [F.inv] at h')
@[simp] private lemma rel_g (a b : Ag m) : Rel F a (F.g b) ↔ Rel F a b := by simp [Rel, F.inv, or_comm]

private lemma chain {a b c : Ag m} (h₁ : Edge p a b) (h₂ : Edge p (F.g b) c) : Rel F a c := by
  have ha := mem_active.mpr ⟨b, h₁⟩; have hb := mem_active.mpr ⟨a, h₁.symm⟩; have hc := mem_active.mpr ⟨F.g b, h₂.symm⟩
  by_contra hn
  have := g_ne F ha; have := g_ne F hb; have := g_ne F hc
  have hac : a ≠ c := fun e => hn (e ▸ rel_self F ha)
  have hac' : a ≠ F.g c := fun e => hn (Or.inl (e ▸ (F.adj c hc).symm))
  have hab : a ≠ b := fun e => edge_irrefl p b (e ▸ h₁)
  have hbc : F.g b ≠ c := fun e => edge_irrefl p c (e ▸ h₂)
  by_cases hab' : a = F.g b
  · exact hn (Or.inl (hab' ▸ h₂))
  by_cases hbc' : b = c
  · exact hn (Or.inl (hbc' ▸ h₁))
  have := F.inv a; have := F.inv b; have := F.inv c
  let S : Finset (Ag m) := {a, F.g a, b, F.g b, c, F.g c}
  have eq : S \ {F.g a, F.g c} = {a, b} ∪ {F.g b, c} := by ext; simp [S]; grind
  have hcl : Edge p (F.g a) (F.g c) := close F (S := S) (by simp [S]) (by simp [S])
    (by have := g_mem F ha; have := g_mem F hb; have := g_mem F hc; intro i; simp only [S, mem_insert, mem_singleton]; grind)
    (by simp [S, F.inv]) (eq ▸ (Pairs.pair h₁ h₁.symm).union (Pairs.pair h₂ h₂.symm) (by simp [disjoint_right]; grind))
  exact hn (Or.inl (by simpa [F.inv] using flip F hcl))

private lemma rel_trans {a b c : Ag m} (h₁ : Rel F a b) (h₂ : Rel F b c) : Rel F a c := by
  have go {i j k} (hij : Edge p i j) (hjk : Edge p j k) : Rel F i k := (rel_g F i k).mp (chain F hij (flip F hjk))
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact go h₁ h₂
  · exact (rel_g F ..).mp (go h₁ h₂)
  · exact chain F h₁ (by simpa [F.inv] using h₂)
  · exact (rel_g F ..).mp (chain F h₁ (by simpa [F.inv] using h₂))

private lemma repair_two (hm : 0 < m) (bad : ¬ Solved p) {s e q t w : Ag m} (he : Edge p s e) (hq : Edge p q t)
    (hw : w ∈ (active p)ᶜ) (far : ¬ Rel F e q) (hc₁ : rk p e q < rk p e s + m)
    (hc₂ : rk p q e < rk p q t + m ∨ rk p t w < rk p t q + m) (hwx : w ≠ mid p s) :
    (mid p s = q ∧ rk p q s + m ≤ rk p q e) ∨ (mid p s = t ∧ rk p t s + m ≤ rk p t w) := by
  have hs := mem_active.mpr ⟨e, he⟩; have heJ := mem_active.mpr ⟨s, he.symm⟩
  have hqJ := mem_active.mpr ⟨t, hq⟩; have ht := mem_active.mpr ⟨q, hq.symm⟩; have hw' := mem_compl.mp hw
  have cross : ∀ i ∈ ({s, e} : Finset (Ag m)), ∀ j ∈ ({q, t} : Finset (Ag m)), ¬ Rel F i j := fun i hi j hj h => by
    have hr₁ : Rel F e i := by rcases mem_insert.mp hi with rfl | hi; exact Or.inl he.symm; rw [mem_singleton.mp hi]; exact rel_self F heJ
    have hr₂ : Rel F j q := by rcases mem_insert.mp hj with rfl | hj; exact rel_self F hqJ; rw [mem_singleton.mp hj]; exact Or.inl hq.symm
    exact far (rel_trans F (rel_trans F hr₁ h) hr₂)
  have dis : Disjoint ({s, e} : Finset (Ag m)) {q, t} := disjoint_left.mpr fun i hi hj =>
    cross _ hi _ hj (by rcases mem_insert.mp hi with rfl | hi; exact rel_self F hs; rw [mem_singleton.mp hi]; exact rel_self F heJ)
  have hd := disjoint_left.mp dis; simp only [mem_insert, mem_singleton] at hd cross
  have hse : s ≠ e := fun eq => edge_irrefl p e (eq ▸ he); have hqt : q ≠ t := fun eq => edge_irrefl p t (eq ▸ hq)
  let K : Finset (Ag m) := {s, e} ∪ {q, t}
  let D i j := (i = s ∧ j = s) ∨ (i = e ∧ j = q) ∨ (i = q ∧ j = e) ∨ (i = t ∧ j = w) ∨ (i = w ∧ j = t)
  have repair : Pairs (insert w K) D := by
    rw [show insert w K = ({s} ∪ {e, q}) ∪ ({t, w} : Finset (Ag m)) by ext; simp [K]; tauto]
    exact (((Pairs.single (a := s) (by simp [D])).union (Pairs.pair (a := e) (b := q) (by simp [D]) (by simp [D]))
      (by simp only [disjoint_left, mem_insert, mem_singleton]; grind)).union
      (Pairs.pair (a := t) (b := w) (by simp [D]) (by simp [D]))
      (by simp only [disjoint_left, mem_union, mem_insert, mem_singleton]; grind))
  obtain ⟨a, ha, hh⟩ := local_failure hm bad hs hw (by intro i; simp only [mem_union, mem_insert, mem_singleton]; grind)
    (F.finish ((Pairs.pair he he.symm).union (Pairs.pair hq hq.symm) dis)) repair (by simp [D]; grind)
    fun i j a b hij hi hj => by
      have := mem_active.mpr ⟨j, hij⟩; have := mem_active.mpr ⟨i, hij.symm⟩
      have : i ≠ j := fun eq => edge_irrefl p j (eq ▸ hij)
      have hr₁ : Rel F i j := Or.inl hij; have := rel_symm F hr₁; simp only [D] at hi hj; grind
  have := mid_ne p hm s; have : mid p s ≠ e := fun eq => by have := he.1; rw [← eq, rk_mid] at this; omega
  simp only [D] at ha; grind

private def Small (i : Ag m) := ∀ j, Edge p i j → j = F.g i
private lemma small_nbr {i j : Ag m} (hi : Small F i) (h : Edge p i j) : Small F j := fun k hk => by
  have hji := hi j h; have h' := flip F hk; rw [hji, F.inv] at h'
  have := Function.Involutive.injective F.inv (hi _ h'); rw [hji, F.inv]; exact this
private lemma small_comp {i j : Ag m} (hi : Small F i) (hr : Rel F i j) : j = i ∨ j = F.g i :=
  hr.elim (fun h => Or.inr (hi _ h)) fun h => Or.inl (Function.Involutive.injective F.inv (hi _ h))
private lemma rank_two {i : Ag m} (hi : ¬ Small F i) : 2 ≤ deg p i := by
  by_contra! hn; apply hi; intro j hj
  have := le_deg hj; have := le_deg (F.adj _ (mem_active.mpr ⟨j, hj⟩))
  have := rk_pos p i j; have := rk_pos p i (F.g i); exact rk_inj p i (by omega)

private lemma isolate_rule (hm : 0 < m) (bad : ¬ Solved p) {y w : Ag m} (hy : y ∈ active p)
    (hw : w ∈ (active p)ᶜ) (ha : Accept p y w) :
    Small F y ∧ mid p (F.g y) = w ∧ rk p w (F.g y) ≤ m ∧ m < rk p w y := by
  let u := worst p y; have he : Edge p y u := worst_edge hy
  obtain ⟨hxu, hr⟩ := repair_one hm bad he.symm hw ha
  have hu := mem_active.mpr ⟨y, he.symm⟩
  have hwy : y ≠ w := fun e => (mem_compl.mp hw) (e ▸ hy)
  have hru : rk p w u ≤ m := by have := rk_other p hwy; omega
  have hry : m < rk p w y := by have := rk_pos p w u; omega
  have hmid : rk p u w = m + 1 := by rw [← hxu, rk_mid]
  have hfst : rk p u y = 1 := by
    have := rk_pos p u y; by_contra! hn
    obtain ⟨_, hh'⟩ := repair_one hm bad he hw (by omega : rk p u w < rk p u y + m); omega
  have hunique : ∀ v, Edge p u v → v = y := fun v hv => by
    by_contra hn
    have : rk p u v ≠ rk p u y := fun h => hn (rk_inj p _ h)
    have := rk_pos p u v
    obtain ⟨_, hh⟩ := repair_one hm bad hv.symm hw (by omega : rk p u w < rk p u v + m)
    have := rk_pos p w v; omega
  have hgu := hunique _ (F.adj _ hu); have hgy : F.g y = u := hgu ▸ F.inv u
  have sm : Small F u := fun v hv => (hunique _ hv).trans hgu.symm
  exact ⟨small_nbr F sm he.symm, hgy ▸ hxu, hgy ▸ hru, hry⟩

private lemma good_rule (hm : 0 < m) (bad : ¬ Solved p) {i q u y : Ag m} (far : ¬ Rel F i q)
    (htop : rk p i q ≤ m) (hu : Edge p i u) (hy : Edge p q y ∧ rk p q i < rk p q y + m) :
    mid p y = u ∧ rk p u y ≤ m ∧ mid p u = q ∧ rk p q u + m ≤ rk p q i := by
  obtain ⟨w, hw, hwx⟩ := other_isolate hm bad (mid p y)
  have hiq : rk p i q < rk p i u + m := by have := rk_pos p i u; omega
  have hb := repair_two F hm bad hy.1.symm hu hw (fun h => far (rel_symm F h)) hy.2 (Or.inl hiq) hwx
  have h₁ : mid p y = u ∧ rk p u y ≤ m := by
    rcases hb with ⟨_, hh⟩ | ⟨he, hh⟩
    · have := rk_pos p i y; omega
    · have huJ := mem_active.mpr ⟨i, hu.symm⟩
      have := rk_other p (show w ≠ u from fun e => (mem_compl.mp hw) (e ▸ huJ)); exact ⟨he, by omega⟩
  obtain ⟨v, hv, hvx⟩ := other_isolate hm bad (mid p u)
  rcases repair_two F hm bad hu.symm hy.1 hv far hiq (Or.inl hy.2) hvx with hh | ⟨hxy, _⟩
  · exact ⟨h₁.1, h₁.2, hh⟩
  · have := h₁.2; rw [← hxy, rk_mid] at this; omega

private lemma no_good_big (hm : 0 < m) (bad : ¬ Solved p) {i q : Ag m} (hi : i ∈ active p) (hq : q ∈ active p)
    (far : ¬ Rel F i q) (ht : rk p i q ≤ m) (ha : Accept p q i) : Small F q := by
  by_contra big; let u := F.g i; have hu : Edge p i u := F.adj _ hi
  have proc : ∀ y, Edge p q y ∧ rk p q i < rk p q y + m → mid p i = y ∧ mid p q = i := fun y hy => by
    have h := good_rule F hm bad far ht hu hy
    have hbig : ¬ Small F y := fun hs => big (small_nbr F hs hy.1.symm)
    have hmid : rk p y u = m + 1 := by rw [← h.1, rk_mid]
    have far' : ¬ Rel F u y := fun hh => far (rel_trans F (Or.inl hu) (rel_trans F hh (Or.inl hy.1.symm)))
    have hzy : Edge p y (worst p y) := worst_edge (mem_active.mpr ⟨q, hy.1.symm⟩)
    have := rank_two F hbig
    have h' := good_rule F hm bad far' h.2.1 hu.symm ⟨hzy, by change _ < deg p y + m; omega⟩
    have hf : rk p y i = 1 := by have := h'.2.2.2; have := rk_pos p y i; omega
    have hqi : q ≠ i := fun eq => far (by simpa only [← eq] using rel_self F hi)
    have : rk p y q ≠ rk p y i := fun eq => hqi (rk_inj p _ eq)
    have h'' := good_rule F hm bad far' h.2.1 hu.symm ⟨hy.1.symm, by have := rk_pos p y q; omega⟩
    exact ⟨h'.2.2.1, h''.1⟩
  have hy : Edge p q (worst p q) ∧ rk p q i < rk p q (worst p q) + m := ⟨worst_edge hq, ha⟩
  have hmid : rk p q i = m + 1 := by rw [← (proc _ hy).2, rk_mid]
  have hfst : rk p q u = 1 := by have := (good_rule F hm bad far ht hu hy).2.2.2; have := rk_pos p q u; omega
  have all : ∀ z, Edge p q z → mid p i = z := fun z hz => by
    have hzu : z ≠ u := fun e => far (rel_trans F (Or.inl hu) (Or.inl (e ▸ hz).symm))
    have : rk p q z ≠ rk p q u := fun eq => hzu (rk_inj p _ eq)
    exact (proc z ⟨hz, by have := rk_pos p q z; omega⟩).1
  exact big fun z hz => (all z hz).symm.trans (all _ (F.adj _ hq))

private lemma mutual_rule (hm : 0 < m) (bad : ¬ Solved p) {i q : Ag m} (hi : i ∈ active p) (hq : q ∈ active p)
    (far : ¬ Rel F i q) (h₁ : Accept p i q) (h₂ : Accept p q i) : Small F i ∧ Rel F (mid p (F.g i)) q := by
  let s := worst p i; let t := worst p q; have hs := worst_edge hi; have ht := worst_edge hq
  obtain ⟨w, hw, hwx⟩ := other_isolate hm bad (mid p s)
  have hh := repair_two F hm bad hs.symm ht hw far h₁ (Or.inl h₂) hwx
  have hsJ := mem_active.mpr ⟨i, hs.symm⟩
  have hdata : Rel F (mid p s) q ∧ rk p (mid p s) s ≤ m := by
    rcases hh with ⟨e, hb⟩ | ⟨e, hb⟩
    · rw [e]; have := rk_other p (show i ≠ q from fun eq => far (by simpa only [← eq] using rel_self F hi))
      exact ⟨rel_self F hq, by dsimp [s] at hb ⊢; omega⟩
    · rw [e]; have htJ := mem_active.mpr ⟨q, ht.symm⟩
      have := rk_other p (show w ≠ t from fun eq => (mem_compl.mp hw) (eq ▸ htJ))
      exact ⟨Or.inl ht.symm, by dsimp [s, t] at hb this ⊢; omega⟩
  have sm : Small F i := by
    by_contra hn; have bigs : ¬ Small F s := fun h => hn (small_nbr F h hs.symm)
    have hfar : ¬ Rel F (mid p s) s := fun h => far (rel_trans F (Or.inl hs) (rel_trans F (rel_symm F h) hdata.1))
    have hxJ : mid p s ∈ active p := by rcases hh with ⟨e, _⟩ | ⟨e, _⟩; exact e ▸ hq; exact e ▸ mem_active.mpr ⟨q, ht.symm⟩
    have hacc : Accept p s (mid p s) := by unfold Accept; rw [rk_mid]; have := rank_two F bigs; omega
    exact bigs (no_good_big F hm bad hxJ hsJ hfar hdata.2 hacc)
  exact ⟨sm, sm _ hs ▸ hdata.1⟩

private noncomputable def comp (i : Ag m) := (active p).filter (Rel F i)
private noncomputable def outside (i : Ag m) := (active p).filter fun j => ¬ Rel F i j
private noncomputable def out (i : Ag m) := (outside F i).filter (Accept p i)
private noncomputable def inc (i : Ag m) := (outside F i).filter fun j => Accept p j i
private noncomputable def both (i : Ag m) := out F i ∩ inc F i
private noncomputable def exc (p : Mkt m) (i : Ag m) := (active p)ᶜ.filter (Accept p i)

private lemma row_caps (hm : 0 < m) (bad : ¬ Solved p) {i : Ag m} (hi : i ∈ active p) :
    2 * (exc p i).card + (both F i).card ≤ 2 ∧ (¬ Small F i → (exc p i).card = 0 ∧ (both F i).card = 0) := by
  have hr (j : Ag m) (hj : j ∈ both F i) : Small F i ∧ Small F j ∧ Rel F (mid p (F.g i)) j := by
    simp only [both, out, inc, outside, mem_inter, mem_filter] at hj
    have h₁ := mutual_rule F hm bad hi hj.1.1.1 hj.1.1.2 hj.1.2 hj.2.2
    have h₂ := mutual_rule F hm bad hj.1.1.1 hi (fun h => hj.1.1.2 (rel_symm F h)) hj.2.2 hj.1.2
    exact ⟨h₁.1, h₂.1, h₁.2⟩
  have hs (w : Ag m) (hw : w ∈ exc p i) := isolate_rule F hm bad hi (mem_filter.mp hw).1 (mem_filter.mp hw).2
  have hex : (exc p i).card ≤ 1 := card_le_one.mpr fun a ha b hb => (hs a ha).2.1.symm.trans (hs b hb).2.1
  refine ⟨?_, fun hn => ⟨card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw => hn (hs w hw).1),
      card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j hj => hn (hr j hj).1)⟩⟩
  rcases (both F i).eq_empty_or_nonempty with he | ⟨j, hj⟩
  · rw [he, card_empty]; omega
  have hj' := hr j hj
  have hxJ : mid p (F.g i) ∈ active p := by rcases hj'.2.2 with h | h <;> exact mem_active.mpr ⟨_, h⟩
  have hem : exc p i = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw => (mem_compl.mp (mem_filter.mp hw).1) ((hs w hw).2.1 ▸ hxJ)
  have hsub : both F i ⊆ {j, F.g j} := fun k hk => mem_insert.mpr (by
    simpa only [mem_singleton] using small_comp F hj'.2.1 (rel_trans F (rel_symm F hj'.2.2) (hr _ hk).2.2))
  have := card_le_card hsub; have hl := card_insert_le j ({F.g j} : Finset (Ag m)); rw [card_singleton] at hl
  rw [hem, card_empty]; omega

private lemma row_size {i : Ag m} (hi : i ∈ active p) : deg p i + m ≤ (exc p i).card + (comp F i).card + (out F i).card := by
  have hd : deg p i ≤ m := (worst_edge hi).1; have : 0 < deg p i := rk_pos p i _
  let B := univ.filter (Accept p i)
  have hc : B.card = deg p i + m - 1 := by
    rw [show B = univ.filter fun j => rk p i j ≤ deg p i + m - 1 by ext j; simp only [B, mem_filter, mem_univ, true_and, Accept]; omega,
      card_choices p i (by omega)]
  have hnot : i ∉ B := by simp only [B, mem_filter, mem_univ, true_and, Accept, rk, CompleteProfile.partnerRank_self]; omega
  have hsub : insert i B ⊆ (exc p i ∪ comp F i) ∪ out F i := by
    have := rel_self F hi; intro j
    simp only [B, exc, comp, out, outside, mem_insert, mem_filter, mem_compl, mem_univ, true_and, mem_union]; grind
  have h := (card_le_card hsub).trans (card_union_le ..); have := card_union_le (exc p i) (comp F i)
  rw [card_insert_of_notMem hnot, hc] at h; omega

private lemma two_d {i : Ag m} (hi : i ∈ active p) : (comp F i).card ≤ 2 * deg p i := by
  let N := (active p).filter (Edge p i)
  have hsub1 : comp F i ⊆ N ∪ N.image F.g := fun j hj => by
    obtain ⟨hj, h | h⟩ := mem_filter.mp hj
    · exact mem_union_left _ (mem_filter.mpr ⟨hj, h⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨F.g j, mem_filter.mpr ⟨g_mem F hj, h⟩, F.inv _⟩)
  have h1 := (card_le_card hsub1).trans (card_union_le ..); have : (N.image F.g).card ≤ N.card := card_image_le
  have h2 := card_le_card (show N ⊆ univ.filter fun j => rk p i j ≤ deg p i from fun j hj => mem_filter.mpr ⟨mem_univ _, le_deg (mem_filter.mp hj).2⟩)
  have : deg p i ≤ m := (worst_edge hi).1; rw [card_choices p i (by omega)] at h2; omega

private lemma small_size {i : Ag m} (hi : i ∈ active p) (hs : Small F i) : (comp F i).card = 2 := by
  have eq : comp F i = {i, F.g i} := by
    ext j; simp only [comp, mem_filter, mem_insert, mem_singleton]
    exact ⟨fun h => small_comp F hs h.2, by rintro (rfl | rfl); exact ⟨hi, rel_self F hi⟩; exact ⟨g_mem F hi, Or.inl (F.adj _ hi)⟩⟩
  rw [eq]; simp [Ne.symm (g_ne F hi)]

private lemma row_eq (hm : 0 < m) (bad : ¬ Solved p) {i : Ag m} (hi : i ∈ active p) :
    (outside F i).card + (both F i).card = 2 * (out F i).card ∧ outside F i ⊆ out F i ∪ inc F i := by
  have hbd (j : Ag m) (hj : j ∈ active p) : (outside F j).card + (both F j).card ≤ 2 * (out F j).card := by
    have hc := card_filter_add_card_filter_not (s := active p) (Rel F j)
    change (comp F j).card + (outside F j).card = (active p).card at hc
    have := row_size F hj; have := two_d F hj
    have hn := card_compl_add_card (active p); simp only [Fintype.card_fin] at hn
    have := isolate_count hm bad; have := (row_caps F hm bad hj).1; omega
  have hbal : ∑ i ∈ active p, (out F i).card = ∑ j ∈ active p, (inc F j).card := by
    have hout (i : Ag m) : (out F i).card = ∑ j ∈ active p, if ¬ Rel F i j ∧ Accept p i j then 1 else 0 := by
      simp [out, outside, filter_filter, sum_boole]
    have hin (j : Ag m) : (inc F j).card = ∑ i ∈ active p, if ¬ Rel F i j ∧ Accept p i j then 1 else 0 := by
      simp only [inc, outside, filter_filter, sum_boole]; congr 1; ext i; simp only [mem_filter]
      have := rel_symm F (a := i) (b := j); have := rel_symm F (a := j) (b := i); tauto
    simp_rw [hout, hin]; exact sum_comm
  have sub (j : Ag m) : out F j ∪ inc F j ⊆ outside F j := union_subset (filter_subset ..) (filter_subset ..)
  have hl (j : Ag m) : (out F j ∪ inc F j).card + (both F j).card = (out F j).card + (inc F j).card :=
    card_union_add_card_inter ..
  have le (j : Ag m) (hj : j ∈ active p) : (inc F j).card ≤ (out F j).card := by
    have := hbd j hj; have := card_le_card (sub j); have := hl j; omega
  have eq : (inc F i).card = (out F i).card := by
    by_contra hn; exact (sum_lt_sum le ⟨i, hi, lt_of_le_of_ne (le i hi) hn⟩).ne hbal.symm
  have := hbd i hi; have := hl i; have := card_le_card (sub i)
  exact ⟨by omega, (eq_of_subset_of_card_le (sub i) (by omega)).ge⟩

private lemma row_rigid (hm : 0 < m) (bad : ¬ Solved p) {i : Ag m} (hi : i ∈ active p) :
    Small F i ∧ deg p i = 1 ∧ (active p)ᶜ.card = 3 := by
  have he := (row_eq F hm bad hi).1
  have hc := card_filter_add_card_filter_not (s := active p) (Rel F i)
  change (comp F i).card + (outside F i).card = (active p).card at hc
  have := row_size F hi; have := two_d F hi
  have hn := card_compl_add_card (active p); simp only [Fintype.card_fin] at hn
  have := isolate_count hm bad; have hcap := row_caps F hm bad hi
  have hs : Small F i := by by_contra hh; obtain ⟨h₁, h₂⟩ := hcap.2 hh; omega
  have := small_size F hi hs; have : 0 < deg p i := rk_pos p i _; exact ⟨hs, by omega, by omega⟩

include F in
private lemma finish_odd (hm : 3 ≤ m) (bad : ¬ Solved p) : False := by
  have hm' : 0 < m := by omega
  have acc_iff {i : Ag m} (hi : i ∈ active p) (j : Ag m) : Accept p i j ↔ rk p i j ≤ m := by
    unfold Accept; rw [(row_rigid F hm' bad hi).2.1]; omega
  have color {i : Ag m} (hi : i ∈ active p) :
      mid p i ∈ (active p)ᶜ ∧ rk p (mid p i) i ≤ m ∧ m < rk p (mid p i) (F.g i) ∧ rk p (F.g i) (mid p i) ≤ m := by
    have hg := g_mem F hi
    have hem : both F (F.g i) = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => by
      simp only [both, out, inc, outside, mem_inter, mem_filter] at hj
      exact hj.1.1.2 (Or.inl ⟨(acc_iff hg j).mp hj.1.2, (acc_iff hj.1.1.1 _).mp hj.2.2⟩)
    have he := (row_eq F hm' bad hg).1; rw [hem, card_empty] at he
    have hc := card_filter_add_card_filter_not (s := active p) (Rel F (F.g i))
    change (comp F (F.g i)).card + (outside F (F.g i)).card = (active p).card at hc
    obtain ⟨hs, hd, hI⟩ := row_rigid F hm' bad hg; have := row_size F hg
    have hn := card_compl_add_card (active p); simp only [Fintype.card_fin] at hn; have := small_size F hg hs
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (exc p (F.g i)).card by omega)
    obtain ⟨hw1, hw2⟩ := mem_filter.mp hw
    obtain ⟨_, hmid, h₁, h₂⟩ := isolate_rule F hm' bad hg hw1 hw2
    rw [F.inv] at hmid h₁; rw [hmid]; exact ⟨hw1, h₁, h₂, (acc_iff hg _).mp hw2⟩
  have pcol {i : Ag m} (hi : i ∈ active p) : mid p i ≠ mid p (F.g i) := fun eq => by
    have h₁ := (color hi).2.2.1; have h₂ := (color (g_mem F hi)).2.1; rw [eq] at h₁; omega
  have acol {i a : Ag m} (hi : i ∈ active p) (ha : a ∈ active p) (far : ¬ Rel F i a) (htop : rk p i a ≤ m) :
      mid p a = mid p (F.g i) := by
    by_contra hne
    have hca := color ha; have hci := color (g_mem F hi)
    have h₁ : rk p i a < rk p i (F.g i) + m := by have := rk_pos p i (F.g i); omega
    have h₂ : rk p (F.g a) (mid p a) < rk p (F.g a) a + m := by have := rk_pos p (F.g a) a; have := hca.2.2.2; omega
    have hh := repair_two F hm' bad (F.adj _ hi).symm (F.adj _ ha) hca.1 far h₁ (Or.inr h₂) hne
    have hn := mem_compl.mp hci.1; have := g_mem F ha
    rcases hh with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at hn <;> contradiction
  have tour {i j : Ag m} (hi : i ∈ active p) (hj : j ∈ active p) (far : ¬ Rel F i j) : rk p i j ≤ m ∨ rk p j i ≤ m := by
    rcases mem_union.mp ((row_eq F hm' bad hi).2 (mem_filter.mpr ⟨hj, far⟩)) with ho | hin
    · exact Or.inl ((acc_iff hi _).mp (mem_filter.mp ho).2)
    · exact Or.inr ((acc_iff hj _).mp (mem_filter.mp hin).2)
  obtain ⟨i, hi⟩ := active_nonempty hm bad
  have hI := (row_rigid F hm' bad hi).2.2; have hcomp := small_size F hi (row_rigid F hm' bad hi).1
  have hn := card_compl_add_card (active p); simp only [Fintype.card_fin] at hn
  have hc := card_filter_add_card_filter_not (s := active p) (Rel F i)
  change (comp F i).card + (outside F i).card = (active p).card at hc
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (outside F i).card by omega)
  obtain ⟨haJ, hfar⟩ := mem_filter.mp ha
  have boom : ∀ z ∈ active p, ∀ b ∈ active p, ¬ Rel F z b → rk p z b ≤ m → False := fun z hz b hb hzb ht => by
    have he := acol hz hb hzb ht; have hgb := g_mem F hb
    have hfar' : ¬ Rel F z (F.g b) := fun h => hzb ((rel_g F ..).mp h)
    rcases tour hz hgb hfar' with h | h
    · exact pcol hb (he.trans (acol hz hgb hfar' h).symm)
    · have he' := acol hgb hz (fun hh => hfar' (rel_symm F hh)) h; rw [F.inv] at he'; exact pcol hz (he'.trans he)
  rcases tour hi haJ hfar with h | h
  · exact boom i hi a haJ hfar h
  · exact boom a haJ i hi (fun hh => hfar (rel_symm F hh)) h

end FrameSec
end Market

theorem main : ¬ (type_of% @FanelliMoscardelli.stability_threshold_tight) := by
  rintro ⟨N₀, h₀, tight⟩
  have upper : Roommates.stabilityThreshold (2 * N₀ + 1) ≤ N₀ :=
    Roommates.stabilityThreshold_le (by omega) fun p => by
      change Solved p; by_contra bad
      obtain ⟨F⟩ := mkFrame (by omega : 0 < N₀) bad
      exact finish_odd F h₀ bad
  rw [tight (2 * N₀ + 1) (by omega)] at upper; omega

end FMShort

theorem OMA.disproof : ¬ (type_of% @FanelliMoscardelli.stability_threshold_tight) := FMShort.main
