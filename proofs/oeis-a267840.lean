import OMAStatements.S_oeis_a267840

/-!
Proof. Count ordered pairs instead of 4-sets: each Klein set `{∅, A, B, A ∆ B}` gives 6 ordered
pairs `(A, B)` of distinct nonempty members. Pairs of matchings `(A, B)` with `A ∆ B` a matching
are exactly pairs with `A ∪ B = U` a matching, so there are `Sum_U 3^|U|` of them. Removing the
pairs with `A = ∅`, `B = ∅` or `A = B` gives `6 a(n) = W3(n) - 3 W1(n) + 2`, where
`Wc(n) = Sum_{matchings U} c^|U|` satisfies `Wc(n+2) = Wc(n+1) + c (n+1) Wc(n)` (delete a vertex).
The recurrence then follows by algebra.
-/

namespace OMA.S_oeis_a267840

open Finset

section gen


open Finset

variable {α : Type*} [DecidableEq α]

def mOn (V : Finset α) : Finset (Finset (Finset α)) :=
  (V.powersetCard 2).powerset.filter fun A => ∀ e ∈ A, ∀ f ∈ A, e ≠ f → Disjoint e f

lemma mem_mOn {V : Finset α} {A : Finset (Finset α)} :
    A ∈ mOn V ↔ (∀ e ∈ A, e ⊆ V ∧ e.card = 2) ∧ ∀ e ∈ A, ∀ f ∈ A, e ≠ f → Disjoint e f := by
  unfold mOn
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun e he => mem_powersetCard.1 (h1 he), h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun e he => mem_powersetCard.2 (h1 e he), h2⟩

lemma mOn_sub {V : Finset α} {A B : Finset (Finset α)} (hA : A ∈ mOn V) (h : B ⊆ A) :
    B ∈ mOn V := by
  rw [mem_mOn] at *
  exact ⟨fun e he => hA.1 e (h he), fun e he f hf hne => hA.2 e (h he) f (h hf) hne⟩

def W (c : ℕ) (V : Finset α) : ℕ := ∑ U ∈ mOn V, c ^ U.card

lemma mOn_erase {V : Finset α} {v : α} {A : Finset (Finset α)} :
    A ∈ mOn (V.erase v) ↔ A ∈ mOn V ∧ ∀ e ∈ A, v ∉ e := by
  simp only [mem_mOn]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun e he => ⟨(h1 e he).1.trans (erase_subset _ _), (h1 e he).2⟩, h2⟩, ?_⟩
    intro e he hv
    have := (h1 e he).1 hv
    simp at this
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun e he => ⟨?_, (h1 e he).2⟩, h2⟩
    intro x hx
    rw [mem_erase]
    exact ⟨fun h => h3 e he (h ▸ hx), (h1 e he).1 hx⟩


lemma ins_mem {V : Finset α} {u v : α} (hvV : v ∈ V) (hu : u ∈ V.erase v) {B : Finset (Finset α)}
    (hB : B ∈ mOn ((V.erase v).erase u)) :
    insert {u, v} B ∈ mOn V ∧ ({u, v} : Finset α) ∉ B := by
  have huv : u ≠ v := (mem_erase.1 hu).1
  have huV : u ∈ V := (mem_erase.1 hu).2
  rw [mOn_erase] at hB
  obtain ⟨hB1, hB2⟩ := hB
  rw [mOn_erase] at hB1
  obtain ⟨hB0, hB3⟩ := hB1
  rw [mem_mOn] at hB0
  refine ⟨?_, fun h => hB3 _ h (by simp)⟩
  rw [mem_mOn]
  refine ⟨?_, ?_⟩
  · intro e he
    rw [mem_insert] at he
    rcases he with rfl | he
    · refine ⟨?_, card_pair huv⟩
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    · exact hB0.1 e he
  · have hd : ∀ f ∈ B, Disjoint ({u, v} : Finset α) f := by
      intro f hf
      rw [disjoint_left]
      intro x hx hxf
      simp at hx
      rcases hx with rfl | rfl
      · exact hB2 f hf hxf
      · exact hB3 f hf hxf
    intro e he f hf hne
    rw [mem_insert] at he hf
    rcases he with rfl | he <;> rcases hf with rfl | hf
    · exact absurd rfl hne
    · exact hd f hf
    · exact (hd e he).symm
    · exact hB0.2 e he f hf hne

lemma split (c : ℕ) {V : Finset α} {v : α} (hv : v ∈ V) :
    W c V = W c (V.erase v) + c * ∑ u ∈ V.erase v, W c ((V.erase v).erase u) := by
  unfold W
  rw [← sum_filter_add_sum_filter_not (mOn V) (fun A => ∀ e ∈ A, v ∉ e)]
  have e1 : (mOn V).filter (fun A => ∀ e ∈ A, v ∉ e) = mOn (V.erase v) := by
    ext A; rw [mem_filter, mOn_erase]
  have e2 : (mOn V).filter (fun A => ¬ ∀ e ∈ A, v ∉ e) =
      (V.erase v).biUnion (fun u => (mOn ((V.erase v).erase u)).image (insert {u, v})) := by
    ext A
    rw [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hA, hne⟩
      push Not at hne
      obtain ⟨e, he, hve⟩ := hne
      have hA' := hA
      rw [mem_mOn] at hA'
      obtain ⟨heV, he2⟩ := hA'.1 e he
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 he2
      have key : ∃ u, u ≠ v ∧ ({x, y} : Finset α) = {u, v} := by
        simp at hve
        rcases hve with rfl | rfl
        · exact ⟨y, hxy.symm, pair_comm _ _⟩
        · exact ⟨x, hxy, rfl⟩
      obtain ⟨u, huv, hxyu⟩ := key
      rw [hxyu] at he heV
      have huV : u ∈ V := heV (by simp)
      refine ⟨u, mem_erase.2 ⟨huv, huV⟩, ?_⟩
      rw [mem_image]
      refine ⟨A.erase {u, v}, ?_, insert_erase he⟩
      rw [mOn_erase, mOn_erase]
      have hsub := mOn_sub hA (erase_subset {u, v} A)
      have hdis : ∀ f ∈ A.erase {u, v}, Disjoint ({u, v} : Finset α) f := by
        intro f hf
        rw [mem_erase] at hf
        exact hA'.2 _ he f hf.2 (Ne.symm hf.1)
      refine ⟨⟨hsub, ?_⟩, ?_⟩
      · intro f hf hvf
        exact disjoint_left.1 (hdis f hf) (by simp) hvf
      · intro f hf huf
        exact disjoint_left.1 (hdis f hf) (by simp) huf
    · rintro ⟨u, hu, hA⟩
      rw [mem_image] at hA
      obtain ⟨B, hB, rfl⟩ := hA
      refine ⟨(ins_mem hv hu hB).1, ?_⟩
      push Not
      exact ⟨{u, v}, mem_insert_self _ _, by simp⟩
  rw [e1, e2, sum_biUnion, mul_sum]
  · congr 1
    apply sum_congr rfl
    intro u hu
    rw [sum_image, mul_sum]
    · apply sum_congr rfl
      intro B hB
      rw [card_insert_of_notMem (ins_mem hv hu hB).2, pow_succ]
      ring
    · intro B hB B' hB' h
      have := congrArg (fun X => X.erase ({u, v} : Finset α)) h
      rwa [erase_insert (ins_mem hv hu hB).2, erase_insert (ins_mem hv hu hB').2] at this
  · intro u hu u' hu' hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro X hX hX'
    rw [mem_image] at hX hX'
    obtain ⟨B, hB, rfl⟩ := hX
    obtain ⟨B', hB', hEq⟩ := hX'
    have hm := (ins_mem hv hu hB).1
    rw [mem_mOn] at hm
    have h1 : ({u', v} : Finset α) ∈ insert {u, v} B := by rw [← hEq]; exact mem_insert_self _ _
    have hne2 : ({u, v} : Finset α) ≠ {u', v} := by
      intro h
      have : u ∈ ({u', v} : Finset α) := h ▸ (by simp)
      simp at this
      rcases this with h | h
      · exact hne h
      · exact (mem_erase.1 hu).1 h
    have := hm.2 _ (mem_insert_self _ _) _ h1 hne2
    exact disjoint_left.1 this (show v ∈ ({u, v} : Finset α) by simp) (by simp)

def w (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | (k + 2) => w c (k + 1) + c * (k + 1) * w c k

lemma mOn_empty : mOn (∅ : Finset α) = {∅} := by
  ext A
  rw [mem_mOn, mem_singleton]
  constructor
  · rintro ⟨h1, -⟩
    rw [eq_empty_iff_forall_notMem]
    intro e he
    have h := h1 e he
    rw [subset_empty] at h
    rw [h.1] at h
    simp at h
  · rintro rfl; simp

lemma W_eq (c : ℕ) : ∀ k (V : Finset α), V.card = k → W c V = w c k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro V hV
    rcases k with _ | k
    · rw [card_eq_zero] at hV
      subst hV
      unfold W
      rw [mOn_empty, sum_singleton, card_empty, pow_zero]
      rfl
    · obtain ⟨v, hv⟩ : V.Nonempty := by rw [← card_pos, hV]; omega
      rw [split c hv]
      have hk : (V.erase v).card = k := by rw [card_erase_of_mem hv, hV]; rfl
      rw [ih k (by omega) _ hk]
      rcases k with _ | j
      · rw [card_eq_zero] at hk
        rw [hk, sum_empty]
        rfl
      · rw [sum_congr rfl (g := fun _ => w c j)]
        · rw [sum_const, hk, smul_eq_mul]
          show _ = w c (j + 1) + c * (j + 1) * w c j
          ring
        · intro u hu
          apply ih j (by omega)
          rw [card_erase_of_mem hu, hk]
          rfl

lemma union_mem {V : Finset α} {A B : Finset (Finset α)} (hA : A ∈ mOn V) (hB : B ∈ mOn V)
    (hAB : symmDiff A B ∈ mOn V) : A ∪ B ∈ mOn V := by
  rw [mem_mOn] at *
  refine ⟨fun e he => ?_, ?_⟩
  · rcases mem_union.1 he with h | h
    · exact hA.1 e h
    · exact hB.1 e h
  · intro e he f hf hne
    rcases mem_union.1 he with h1 | h1 <;> rcases mem_union.1 hf with h2 | h2
    · exact hA.2 e h1 f h2 hne
    · by_cases heB : e ∈ B
      · exact hB.2 e heB f h2 hne
      by_cases hfA : f ∈ A
      · exact hA.2 e h1 f hfA hne
      exact hAB.2 e (mem_symmDiff.2 (Or.inl ⟨h1, heB⟩)) f (mem_symmDiff.2 (Or.inr ⟨h2, hfA⟩)) hne
    · by_cases heA : e ∈ A
      · exact hA.2 e heA f h2 hne
      by_cases hfB : f ∈ B
      · exact hB.2 e h1 f hfB hne
      exact hAB.2 e (mem_symmDiff.2 (Or.inr ⟨h1, heA⟩)) f (mem_symmDiff.2 (Or.inl ⟨h2, hfB⟩)) hne
    · exact hB.2 e h1 f h2 hne

lemma card_cover {β : Type*} [DecidableEq β] (U : Finset β) :
    ((U.powerset ×ˢ U.powerset).filter (fun p => p.1 ∪ p.2 = U)).card = 3 ^ U.card := by
  rw [card_filter, sum_product]
  have h : ∀ A ∈ U.powerset, (∑ B ∈ U.powerset, if A ∪ B = U then 1 else 0) = 2 ^ A.card := by
    intro A hA
    rw [mem_powerset] at hA
    rw [← card_filter, ← card_powerset A]
    apply card_nbij' (fun B => B ∩ A) (fun C => (U \ A) ∪ C)
    · intro B hB
      simp only [coe_filter, Set.mem_ofPred_eq, mem_coe, mem_powerset] at hB ⊢
      exact inter_subset_right
    · intro C hC
      simp only [coe_filter, Set.mem_ofPred_eq, mem_coe, mem_powerset] at hC ⊢
      refine ⟨union_subset sdiff_subset (hC.trans hA), ?_⟩
      ext x
      simp only [mem_union, mem_sdiff]
      constructor
      · rintro (h | h | h)
        · exact hA h
        · exact h.1
        · exact hA (hC h)
      · intro hx
        by_cases hxA : x ∈ A
        · exact Or.inl hxA
        · exact Or.inr (Or.inl ⟨hx, hxA⟩)
    · intro B hB
      simp only [coe_filter, Set.mem_ofPred_eq, mem_coe, mem_powerset] at hB
      obtain ⟨hBU, hAB⟩ := hB
      ext x
      simp only [mem_union, mem_sdiff, mem_inter]
      have hx := fun x => (Finset.ext_iff.1 hAB x)
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
        · have := (hx x).2 h1
          rw [mem_union] at this
          tauto
        · exact h1
      · intro h
        by_cases hxA : x ∈ A
        · exact Or.inr ⟨h, hxA⟩
        · exact Or.inl ⟨hBU h, hxA⟩
    · intro C hC
      simp only [mem_coe, mem_powerset] at hC
      ext x
      simp only [mem_union, mem_sdiff, mem_inter]
      constructor
      · rintro ⟨(⟨-, h⟩ | h), h'⟩
        · exact absurd h' h
        · exact h
      · intro h
        exact ⟨Or.inr h, hC h⟩
  rw [sum_congr rfl h]
  have := sum_pow_mul_eq_add_pow (2 : ℕ) 1 U
  simp only [one_pow, mul_one] at this
  rw [this]

lemma card_Q (V : Finset α) :
    (((mOn V) ×ˢ (mOn V)).filter (fun p => symmDiff p.1 p.2 ∈ mOn V)).card = W 3 V := by
  rw [card_eq_sum_card_fiberwise (f := fun p => p.1 ∪ p.2) (t := mOn V)]
  · unfold W
    apply sum_congr rfl
    intro U hU
    rw [← card_cover U]
    congr 1
    ext ⟨A, B⟩
    simp only [mem_filter, mem_product, mem_powerset]
    constructor
    · rintro ⟨⟨⟨-, -⟩, -⟩, rfl⟩
      exact ⟨⟨subset_union_left, subset_union_right⟩, rfl⟩
    · rintro ⟨⟨hA, hB⟩, rfl⟩
      refine ⟨⟨⟨mOn_sub hU hA, mOn_sub hU hB⟩, mOn_sub hU ?_⟩, rfl⟩
      exact symmDiff_le_sup
  · intro p hp
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp
    exact union_mem hp.1.1 hp.1.2 hp.2

def Qs (V : Finset α) := ((mOn V) ×ˢ (mOn V)).filter (fun p => symmDiff p.1 p.2 ∈ mOn V)
def Ps (V : Finset α) := (Qs V).filter (fun p => p.1 ≠ ∅ ∧ p.2 ≠ ∅ ∧ p.1 ≠ p.2)
def Gs (V : Finset α) := ((mOn V).powersetCard 4).filter
  (fun S => ∅ ∈ S ∧ ∀ A ∈ S, ∀ B ∈ S, symmDiff A B ∈ S)

lemma empty_mem (V : Finset α) : (∅ : Finset (Finset α)) ∈ mOn V := by
  rw [mem_mOn]; simp

lemma Q_split (V : Finset α) : (Qs V).card + 2 = (Ps V).card + 3 * (mOn V).card := by
  have h0 := empty_mem V
  set M := mOn V with hM
  set R := (Qs V).filter (fun p => ¬ (p.1 ≠ ∅ ∧ p.2 ≠ ∅ ∧ p.1 ≠ p.2)) with hR
  have hQ : (Qs V).card = (Ps V).card + R.card :=
    (card_filter_add_card_filter_not _).symm
  have hR1 : R.card = (R.filter (fun p => p.1 = ∅)).card + (R.filter (fun p => ¬ p.1 = ∅)).card :=
    (card_filter_add_card_filter_not _).symm
  have hR2 : (R.filter (fun p => ¬ p.1 = ∅)).card =
      ((R.filter (fun p => ¬ p.1 = ∅)).filter (fun p => p.2 = ∅)).card +
      ((R.filter (fun p => ¬ p.1 = ∅)).filter (fun p => ¬ p.2 = ∅)).card :=
    (card_filter_add_card_filter_not _).symm
  have e1 : R.filter (fun p => p.1 = ∅) = M.image (fun B => (∅, B)) := by
    ext ⟨A, B⟩
    simp only [hR, Qs, mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨-, hB⟩, -⟩, -⟩, rfl⟩
      exact ⟨B, hB, rfl, rfl⟩
    · rintro ⟨B', hB', rfl, rfl⟩
      refine ⟨⟨⟨⟨h0, hB'⟩, ?_⟩, fun h => h.1 rfl⟩, rfl⟩
      rw [← bot_eq_empty, bot_symmDiff]; exact hB'
  have e2 : (R.filter (fun p => ¬ p.1 = ∅)).filter (fun p => p.2 = ∅) =
      (M.erase ∅).image (fun A => (A, ∅)) := by
    ext ⟨A, B⟩
    simp only [hR, Qs, mem_filter, mem_product, mem_image, Prod.mk.injEq, mem_erase]
    constructor
    · rintro ⟨⟨⟨⟨⟨hA, -⟩, -⟩, -⟩, hA0⟩, rfl⟩
      exact ⟨A, ⟨hA0, hA⟩, rfl, rfl⟩
    · rintro ⟨A', ⟨hA0, hA'⟩, rfl, rfl⟩
      refine ⟨⟨⟨⟨⟨hA', h0⟩, ?_⟩, fun h => h.2.1 rfl⟩, hA0⟩, rfl⟩
      rw [← bot_eq_empty, symmDiff_bot]; exact hA'
  have e3 : (R.filter (fun p => ¬ p.1 = ∅)).filter (fun p => ¬ p.2 = ∅) =
      (M.erase ∅).image (fun A => (A, A)) := by
    ext ⟨A, B⟩
    simp only [hR, Qs, mem_filter, mem_product, mem_image, Prod.mk.injEq, mem_erase]
    constructor
    · rintro ⟨⟨⟨⟨⟨hA, -⟩, -⟩, hn⟩, hA0⟩, hB0⟩
      have hAB : A = B := by
        by_contra h
        exact hn ⟨hA0, hB0, h⟩
      subst hAB
      exact ⟨A, ⟨hA0, hA⟩, rfl, rfl⟩
    · rintro ⟨A', ⟨hA0, hA'⟩, rfl, rfl⟩
      refine ⟨⟨⟨⟨⟨hA', hA'⟩, ?_⟩, fun h => h.2.2 rfl⟩, hA0⟩, hA0⟩
      rw [symmDiff_self, bot_eq_empty]; exact h0
  have c1 : (M.image (fun B => ((∅ : Finset (Finset α)), B))).card = M.card :=
    card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)
  have c2 : ((M.erase ∅).image (fun A => (A, (∅ : Finset (Finset α))))).card = M.card - 1 := by
    rw [card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), card_erase_of_mem h0]
  have c3 : ((M.erase ∅).image (fun A => (A, A))).card = M.card - 1 := by
    rw [card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), card_erase_of_mem h0]
  have hpos : 0 < M.card := card_pos.2 ⟨_, h0⟩
  rw [hQ, hR1, hR2, e1, e2, e3, c1, c2, c3]
  omega

def tq (A B : Finset (Finset α)) : Finset (Finset (Finset α)) := {∅, A, B, symmDiff A B}

lemma tq_closed (A B : Finset (Finset α)) :
    ∀ X ∈ tq A B, ∀ Y ∈ tq A B, symmDiff X Y ∈ tq A B := by
  unfold tq
  simp only [mem_insert, mem_singleton]
  have e : symmDiff B (symmDiff A B) = A := by
    rw [symmDiff_comm A B, symmDiff_symmDiff_cancel_left]
  intro X hX Y hY
  rcases hX with hX|hX|hX|hX <;> rcases hY with hY|hY|hY|hY <;> rw [hX, hY] <;>
    simp [← bot_eq_empty, symmDiff_symmDiff_cancel_left, symmDiff_symmDiff_cancel_right,
      symmDiff_symmDiff_self', symmDiff_comm B A, e]

lemma tq_card {A B : Finset (Finset α)} (h1 : A ≠ ∅) (h2 : B ≠ ∅) (h3 : A ≠ B) :
    (tq A B).card = 4 := by
  unfold tq
  have hC1 : symmDiff A B ≠ ∅ := by rw [← bot_eq_empty, Ne, symmDiff_eq_bot]; exact h3
  have hC2 : symmDiff A B ≠ A := by rw [Ne, symmDiff_eq_left, bot_eq_empty]; exact h2
  have hC3 : symmDiff A B ≠ B := by rw [Ne, symmDiff_eq_right, bot_eq_empty]; exact h1
  rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hC3.symm]
  · simp [hC2.symm, h3]
  · simp [h1.symm, h2.symm, hC1.symm]

lemma P_six (V : Finset α) : (Ps V).card = 6 * (Gs V).card := by
  rw [card_eq_sum_card_fiberwise (f := fun p => tq p.1 p.2) (t := Gs V)]
  · rw [sum_congr rfl (g := fun _ => 6), sum_const, smul_eq_mul, mul_comm]
    intro S hS
    have hS' := hS
    simp only [Gs, mem_filter, mem_powersetCard] at hS'
    obtain ⟨⟨hSM, hS4⟩, hS0, hScl⟩ := hS'
    have h3 : (S.erase ∅).card = 3 := by rw [card_erase_of_mem hS0, hS4]
    have : (Ps V).filter (fun p => tq p.1 p.2 = S) = (S.erase ∅).offDiag := by
      ext ⟨A, B⟩
      simp only [Ps, Qs, mem_filter, mem_product, mem_offDiag, mem_erase]
      constructor
      · rintro ⟨⟨-, hA0, hB0, hAB⟩, rfl⟩
        exact ⟨⟨hA0, by simp [tq]⟩, ⟨hB0, by simp [tq]⟩, hAB⟩
      · rintro ⟨⟨hA0, hA⟩, ⟨hB0, hB⟩, hAB⟩
        have hC := hScl A hA B hB
        refine ⟨⟨⟨⟨hSM hA, hSM hB⟩, hSM hC⟩, hA0, hB0, hAB⟩, ?_⟩
        apply eq_of_subset_of_card_le
        · intro X hX
          simp only [tq, mem_insert, mem_singleton] at hX
          rcases hX with rfl | rfl | rfl | rfl <;> assumption
        · rw [hS4, tq_card hA0 hB0 hAB]
    rw [this, offDiag_card, h3]
  · intro p hp
    rw [mem_coe] at hp
    simp only [Ps, Qs, mem_filter, mem_product] at hp
    obtain ⟨⟨⟨hA, hB⟩, hC⟩, hA0, hB0, hAB⟩ := hp
    rw [mem_coe]
    simp only [Gs, mem_filter, mem_powersetCard]
    refine ⟨⟨?_, tq_card hA0 hB0 hAB⟩, by simp [tq], tq_closed _ _⟩
    intro X hX
    simp only [tq, mem_insert, mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact empty_mem V
    · exact hA
    · exact hB
    · exact hC


end gen

lemma six_a (n : ℕ) : 6 * (a n : ℚ) = (w 3 n : ℚ) - 3 * (w 1 n : ℚ) + 2 := by
  have h1 := Q_split (Finset.univ : Finset (Fin n))
  have h2 := card_Q (Finset.univ : Finset (Fin n))
  have h3 := P_six (Finset.univ : Finset (Fin n))
  have h4 := W_eq 3 n (Finset.univ : Finset (Fin n)) (by simp)
  have h5 := W_eq 1 n (Finset.univ : Finset (Fin n)) (by simp)
  have h6 : W 1 (Finset.univ : Finset (Fin n)) = (mOn (Finset.univ : Finset (Fin n))).card := by
    simp [W]
  have h7 : a n = (Gs (Finset.univ : Finset (Fin n))).card := by
    unfold a Gs matchings mOn
    congr 1
    ext S
    simp only [mem_filter, mem_powersetCard, subset_iff, mem_powerset]
  have h8 : (Qs (Finset.univ : Finset (Fin n))).card = W 3 (Finset.univ : Finset (Fin n)) := h2
  rw [h8, h3, h4] at h1
  rw [h6] at h5
  rw [h7]
  have : (w 3 n : ℚ) + 2 = 6 * (Gs (Finset.univ : Finset (Fin n))).card + 3 * w 1 n := by
    rw [← h5]; exact_mod_cast h1
  linarith

lemma w_succ (c k : ℕ) : (w c (k + 2) : ℚ) = w c (k + 1) + c * (k + 1) * w c k := by
  rw [w]; push_cast; ring

theorem solution_main : ∀ n : ℕ, 6 ≤ n →
    ((n : ℤ) - 4) * ((n : ℤ) - 2) * (a n : ℤ) =
      3 * ((n : ℤ) ^ 2 - 5 * n + 5) * (a (n - 1) : ℤ)
      + ((n : ℤ) - 1) * (4 * (n : ℤ) ^ 2 - 27 * n + 41) * (a (n - 2) : ℤ)
      - ((n : ℤ) - 2) * ((n : ℤ) - 1) * (8 * (n : ℤ) - 29) * (a (n - 3) : ℤ)
      - ((n : ℤ) - 3) * ((n : ℤ) - 2) * ((n : ℤ) - 1) * (3 * (n : ℤ) - 16) * (a (n - 4) : ℤ)
      + 3 * ((n : ℤ) - 4) * ((n : ℤ) - 3) * ((n : ℤ) - 2) * ((n : ℤ) - 1) * (a (n - 5) : ℤ) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have e1 : m + 6 - 1 = m + 5 := by omega
  have e2 : m + 6 - 2 = m + 4 := by omega
  have e3 : m + 6 - 3 = m + 3 := by omega
  have e4 : m + 6 - 4 = m + 2 := by omega
  have e5 : m + 6 - 5 = m + 1 := by omega
  rw [e1, e2, e3, e4, e5]
  have key : ∀ k, (a k : ℚ) = ((w 3 k : ℚ) - 3 * (w 1 k : ℚ) + 2) / 6 := by
    intro k; have := six_a k; linarith
  have goalQ : (((m + 6 : ℕ) : ℚ) - 4) * (((m + 6 : ℕ) : ℚ) - 2) * (a (m + 6) : ℚ) =
      3 * (((m + 6 : ℕ) : ℚ) ^ 2 - 5 * ((m + 6 : ℕ) : ℚ) + 5) * (a (m + 5) : ℚ)
      + (((m + 6 : ℕ) : ℚ) - 1) * (4 * ((m + 6 : ℕ) : ℚ) ^ 2 - 27 * ((m + 6 : ℕ) : ℚ) + 41)
        * (a (m + 4) : ℚ)
      - (((m + 6 : ℕ) : ℚ) - 2) * (((m + 6 : ℕ) : ℚ) - 1) * (8 * ((m + 6 : ℕ) : ℚ) - 29)
        * (a (m + 3) : ℚ)
      - (((m + 6 : ℕ) : ℚ) - 3) * (((m + 6 : ℕ) : ℚ) - 2) * (((m + 6 : ℕ) : ℚ) - 1)
        * (3 * ((m + 6 : ℕ) : ℚ) - 16) * (a (m + 2) : ℚ)
      + 3 * (((m + 6 : ℕ) : ℚ) - 4) * (((m + 6 : ℕ) : ℚ) - 3) * (((m + 6 : ℕ) : ℚ) - 2)
        * (((m + 6 : ℕ) : ℚ) - 1) * (a (m + 1) : ℚ) := by
    rw [key, key, key, key, key, key]
    have r6 := w_succ 3 (m + 4)
    have r5 := w_succ 3 (m + 3)
    have r4 := w_succ 3 (m + 2)
    have r3 := w_succ 3 (m + 1)
    have s6 := w_succ 1 (m + 4)
    have s5 := w_succ 1 (m + 3)
    have s4 := w_succ 1 (m + 2)
    have s3 := w_succ 1 (m + 1)
    simp only [show m + 4 + 2 = m + 6 from rfl, show m + 4 + 1 = m + 5 from rfl,
      show m + 3 + 2 = m + 5 from rfl, show m + 3 + 1 = m + 4 from rfl,
      show m + 2 + 2 = m + 4 from rfl, show m + 2 + 1 = m + 3 from rfl,
      show m + 1 + 2 = m + 3 from rfl, show m + 1 + 1 = m + 2 from rfl] at r6 r5 r4 r3 s6 s5 s4 s3
    rw [r6, r5, r4, r3, s6, s5, s4, s3]
    push_cast
    ring
  have := goalQ
  exact_mod_cast this

end OMA.S_oeis_a267840

theorem OMA.solution : type_of% @OMA.S_oeis_a267840.main := OMA.S_oeis_a267840.solution_main
