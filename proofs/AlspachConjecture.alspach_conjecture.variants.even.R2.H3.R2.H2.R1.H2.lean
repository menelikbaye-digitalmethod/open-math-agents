import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H2_R1
import Mathlib

/-! Alspach odd -/

namespace A
open SimpleGraph Multiset AlspachConjecture
open scoped Classical
abbrev ὖ := Multiset
abbrev ὗ := Finset
abbrev ὘ := List
abbrev Ὑ := Sym2
abbrev ὚ := Option
abbrev Ὓ := Bool
abbrev ὜ := DecidableEq
abbrev Ὕ := Fintype
abbrev ὞ := SimpleGraph
abbrev Ὗ := completeGraph
abbrev ὠ : type_of% @SimpleGraph.Cycle := @SimpleGraph.Cycle
abbrev ὡ : type_of% @SimpleGraph.Cycle.length := @SimpleGraph.Cycle.length
abbrev ὢ : type_of% @Equiv.Perm := @Equiv.Perm
abbrev ὣ : type_of% @Relation.EqvGen := @Relation.EqvGen
abbrev ὤ : type_of% @Prod.fst := @Prod.fst
abbrev ὥ : type_of% @congrArg := @congrArg
abbrev ὦ : type_of% @Sum.elim := @Sum.elim
abbrev ὧ : type_of% @Fin.last := @Fin.last
abbrev Ὠ : type_of% @Fin.cast := @Fin.cast
abbrev Ὡ : type_of% @finRotate := @finRotate
abbrev Ὢ : type_of% @Function.Embedding.inr := @Function.Embedding.inr
lemma Ὣ : type_of% @Sym2.eq_swap := @Sym2.eq_swap
lemma Ὤ : type_of% @Sym2.ind := @Sym2.ind
lemma Ὥ : type_of% @Equiv.swap_apply_of_ne_of_ne := @Equiv.swap_apply_of_ne_of_ne
lemma Ὦ : type_of% @Multiset.nodup_iff_count_eq_one := @Multiset.nodup_iff_count_eq_one
lemma Ὧ : type_of% @Multiset.nodup_iff_count_le_one := @Multiset.nodup_iff_count_le_one
lemma ὰ : type_of% @Multiset.induction_on := @Multiset.induction_on
lemma ά : type_of% @List.nodup_append := @List.nodup_append
lemma ὲ : type_of% @List.nodup_map_iff := @List.nodup_map_iff
lemma έ : type_of% @List.mem_of_mem_tail := @List.mem_of_mem_tail
lemma ὴ : type_of% @List.toFinset_card_of_nodup := @List.toFinset_card_of_nodup
lemma ή : type_of% @List.exists_cons_of_ne_nil := @List.exists_cons_of_ne_nil
lemma ὶ : type_of% @List.mem_cons_of_mem := @List.mem_cons_of_mem
lemma ί : type_of% @List.map_eq_cons_iff := @List.map_eq_cons_iff
lemma ὸ : type_of% @Finset.sum_insert := @Finset.sum_insert
lemma ό : type_of% @Finset.sum_add_distrib := @Finset.sum_add_distrib
lemma ὺ : type_of% @Finset.sum_filter := @Finset.sum_filter
lemma ύ : type_of% @Finset.inter_subset_right := @Finset.inter_subset_right
lemma ὼ : type_of% @Finset.inter_subset_left := @Finset.inter_subset_left
lemma ώ : type_of% @Finset.induction := @Finset.induction
lemma ὾ : type_of% @List.nodup_cons := @List.nodup_cons
lemma ὿ : type_of% @List.mem_toFinset := @List.mem_toFinset
lemma ᾀ : type_of% @List.mem_map := @List.mem_map
lemma ᾁ : type_of% @List.mem_cons := @List.mem_cons
lemma ᾂ : type_of% @List.mem_flatMap := @List.mem_flatMap
lemma ᾃ : type_of% @List.all_eq_true := @List.all_eq_true
lemma ᾄ : type_of% @Multiset.map_add := @Multiset.map_add
lemma ᾅ : type_of% @Multiset.singleton_add := @Multiset.singleton_add
lemma ᾆ : type_of% @Bool.and_eq_true := @Bool.and_eq_true
lemma ᾇ : type_of% @Function.comp_def := @Function.comp_def
lemma ᾈ : type_of% @List.map_map := @List.map_map
lemma ᾉ : type_of% @List.map_cons := @List.map_cons
lemma ᾊ : type_of% @decide_eq_true_eq := @decide_eq_true_eq
abbrev ᾋ := Fin
section
variable {V : Type*} [὜ V]
abbrev Ë (V : Type*) := ὖ (ὠ (Ὗ V))
def Â (P : Ë V) : ὖ (Ὑ V) := P.bind λ C => (C.edges : ὖ (Ὑ V))
abbrev é (V : Type*) [Ὕ V] [὜ V] : ὖ (Ὑ V) := (Ὗ V).edgeFinset.val
def Æ (V : Type*) [Ὕ V] [὜ V] : Set (ὖ (Ὑ V)) := {é V}
lemma Ġ [Ὕ V] {A : ὖ (Ὑ V)} (h : A ∈ Æ V) : A ≤ é V := le_of_eq h
end
def Č {V : Type*} (b : ὘ (V × V)) : ὘ V :=
  b.flatMap λ p => [p.1, p.2]
section
variable {V : Type*} [Ὕ V] (G : ὞ V) [DecidableRel G.Adj]
lemma Ŗ (H : G.Connected) (A : ∀ v, G.degree v ≤ 2)
    (x : V) (K : G.degree x = 1) : ∃! y, y ≠ x ∧ G.degree y = 1 := by
  let j := Finset.univ.filter (λ v => G.degree v = 1)
  have M := H.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card] at M
  have B := Finset.sum_le_sum (s := Finset.univ) (λ v _ =>
    show G.degree v + (if G.degree v = 1 then 1 else 0) ≤ 2 by
      split_ifs with h <;> have := A v <;> omega)
  rw [ό, G.sum_degrees_eq_twice_card_edges] at B
  have hend : j.card ≤ 2 := by
    simp [j] at B ⊢
    omega
  obtain ⟨y, J, k, hodd⟩ := G.exists_ne_odd_degree_of_exists_odd_degree x (by simp [K])
  have E : G.degree y = 1 := by have := A y; omega
  have D : x ∈ j := by simp [j, K]
  have he := Finset.card_erase_of_mem D
  have ὁ := Finset.card_le_one.mp (by omega : (j.erase x).card ≤ 1)
  refine ⟨y, ⟨J, E⟩, ?_⟩
  rintro z ⟨hz, hz1⟩
  exact ὁ z (by simp [j, hz, hz1]) y (by simp [j, J, E])
lemma Ű (D : ∀ v, G.degree v ≤ 2) (x : V) (J : G.degree x = 1) :
    ∃! y, y ≠ x ∧ G.Reachable x y ∧ G.degree y = 1 := by
  let C := G.connectedComponentMk x
  let : Ὕ C := Subtype.fintype _
  have deg (v : C) : C.toSimpleGraph.degree v = G.degree v.val := by
    have L : G.neighborSet v.val ⊆ C.supp := by
      intro w K
      exact (ConnectedComponent.sound (show G.Adj v.val w from K).reachable.symm).trans v.property
    convert! degree_induce_of_neighborSet_subset (v := v) L using 1
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [mem_neighborFinset]
    rfl
  let B : C := ⟨x, rfl⟩
  obtain ⟨y, ⟨E, H⟩, unique⟩ := Ŗ C.toSimpleGraph C.connected_toSimpleGraph
    (λ v => (deg v).trans_le (D _)) B ((deg B).trans J)
  refine ⟨y.val, ⟨λ e => E (Subtype.ext e), C.reachable_of_mem_supp B.property y.property,
    (deg y).symm.trans H⟩, ?_⟩
  rintro z ⟨hz, hr, hz1⟩
  let z' : C := ⟨z, ConnectedComponent.sound hr.symm⟩
  exact ὥ Subtype.val (unique z' ⟨λ e => hz (ὥ Subtype.val e), (deg z').trans hz1⟩)
end
section
variable {V : Type*}
def À (a : V) : ὘ V → V → ὖ (Ὑ V)
  | [], b => {s(a,b)}
  | x :: c, b => s(a,x) ::ₘ À x c b
lemma á (a b c : V) (f j : ὘ V) :
    À a (f ++ b :: j) c = À a f b + À b j c := by
  induction f generalizing a with
  | nil => simp [À]
  | cons x f k => simp [À, k]
lemma ģ (a b : V) (f : ὘ V) :
    À a f.reverse b = À b f a := by
  induction f generalizing a b with
  | nil => simp [À, Ὣ]
  | cons x f j =>
    rw [List.reverse_cons, á, j, À, À, add_comm, ᾅ]
    congr 1
    exact Ὣ
lemma ϭ (a b : V) (d : ὘ V) :
    (List.zipWith (s(·,·)) (a :: (d ++ [b])) (d ++ [b]) : ὘ (Ὑ V)) =
      (match d with
        | [] => [s(a,b)]
        | x :: g => s(a,x) :: List.zipWith (s(·,·)) (x :: (g ++ [b])) (g ++ [b])) := by
  cases d <;> rfl
lemma Ř (a b : V) (j : ὘ V) :
    (↑(List.zipWith (s(·,·)) (a :: (j ++ [b])) (j ++ [b])) : ὖ (Ὑ V)) =
      À a j b := by
  induction j generalizing a with
  | nil => rfl
  | cons x j k => rw [ϭ]; exact ὥ (s(a,x) ::ₘ ·) (k x)
lemma ã (u : V) (B : ὘ V) (G : (u :: B).Nodup) (K : 2 ≤ B.length) :
    ∃ C : ὠ (Ὗ V), C.length = B.length + 1 ∧
      (C.edges : ὖ (Ὑ V)) = À u B u := by
  have J : (B ++ [u]).Nodup := by
    simp [ά]
    exact ⟨(὾.mp G).2, λ _ h e => (὾.mp G).1 (e ▸ h)⟩
  have E : (u :: (B ++ [u])).IsChain (Ὗ V).Adj := by
    cases B with
    | nil => simp at K
    | cons x B =>
      apply List.isChain_cons_cons.mpr
      exact ⟨λ e => (὾.mp G).1 (ᾁ.mpr (Or.inl e)), J.isChain⟩
  let p := Walk.ofSupport (u :: (B ++ [u])) (by simp) E
  let q : (Ὗ V).Walk u u := p.copy rfl (by simp)
  have D : q.support = u :: (B ++ [u]) := by rw [show q.support = p.support from Walk.support_copy .., Walk.support_ofSupport]
  have F : q.length = B.length + 1 := by
    have h := q.length_support
    rw [D] at h
    simp at h
    omega
  have H : q.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, by omega⟩
    rw [Walk.isPath_def, q.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)),
      D, List.tail_cons]
    exact J
  refine ⟨⟨u, q, H⟩, F, ?_⟩
  change (q.edges : ὖ (Ὑ V)) = _
  rw [Walk.edges_eq_zipWith_support, D, List.tail_cons, Ř]
lemma í [὜ V] (C : ὠ (Ὗ V)) (u : V)
    (B : u ∈ C.walk.support) :
    ∃ j : ὘ V, (u :: j).Nodup ∧ 2 ≤ j.length ∧
      C.length = j.length + 1 ∧ (C.edges : ὖ (Ὑ V)) = À u j u ∧
      ∀ x, x ∈ u :: j ↔ x ∈ C.walk.support := by
  let p := C.walk.rotate u B
  have h := C.isCycle.rotate B
  change p.IsCycle at h
  let j := p.tail.support.dropLast
  have A : p.support = u :: (j ++ [u]) := by
    rw [← p.cons_tail_support, ← p.support_tail_of_not_nil h.not_nil, ← p.tail.dropLast_support_concat]
  have D := h.nodup_dropLast_support
  rw [A, ← List.cons_append, List.dropLast_concat] at D
  have E : C.length = j.length + 1 := by
    have e := p.length_support
    rw [A] at e
    change C.walk.length = _
    simpa [p, Nat.add_assoc] using e.symm
  have F := C.isCycle.three_le_length
  change 3 ≤ C.length at F
  refine ⟨j, D, by omega, E, ?_, ?_⟩
  · change (C.walk.edges : ὖ (Ὑ V)) = _
    rw [← Multiset.coe_eq_coe.mpr (C.walk.rotate_edges u B).perm]
    change (p.edges : ὖ (Ὑ V)) = _
    rw [Walk.edges_eq_zipWith_support, A, List.tail_cons, Ř]
  · intro x
    rw [← C.walk.mem_support_rotate_iff u B]
    change _ ↔ x ∈ p.support
    simp [A, or_comm]
lemma Κ (u v : V) (A B : ὘ V) (h : (u :: (A ++ v :: B)).Nodup)
    (H : 2 ≤ (A ++ v :: B).length) (i j : Ὓ) :
    ∃ C : ὠ (Ὗ V), C.length = (A ++ v :: B).length + 1 ∧
      (C.edges : ὖ (Ὑ V)) =
        (if i then À v A u else À u A v) +
        (if j then À u B v else À v B u) := by
  let k (z : Ὓ) (E : ὘ V) := if z then E.reverse else E
  have D (z : Ὓ) (E : ὘ V) : (k z E).Perm E := by
    cases z <;> simp [k]
  have G := (D i A).append ((D j B).cons v)
  obtain ⟨C, F, J⟩ := ã u _ (((G.cons u).nodup_iff).mpr h)
    (G.length_eq.symm ▸ H)
  refine ⟨C, F.trans (ὥ (· + 1) G.length_eq), ?_⟩
  rw [J, á]
  cases i <;> cases j <;> simp [k, ģ]
end
section
variable {V : Type*} [὜ V]
def Å (u v x : V) : Prop := x ≠ u ∧ x ≠ v
instance (u v x : V) : Decidable (Å u v x) := inferInstanceAs (Decidable (_ ∧ _))
def Ã (u v x : V) (E : ὖ (Ὑ V)) : ℕ :=
  if Å u v x then E.count s(u,x) + E.count s(v,x) else 0
lemma è (u v x : V) (E F : ὖ (Ὑ V)) :
    Ã u v x (E + F) = Ã u v x E + Ã u v x F := by
  by_cases h : Å u v x <;> simp [Ã, h]
  omega
lemma ĵ {u v a x : V} (j : u ≠ v)
    (q : a = u ∨ a = v) (k : Å u v x) (t : V) :
    Ã u v t {s(a,x)} = if x = t then 1 else 0 := by
  rcases q with rfl | rfl <;> unfold Å at k <;>
    simp [Ã, Å, count_singleton, j, Ne.symm j] <;> grind
lemma ń {u v a b : V}
    (h : (Å u v a ∧ Å u v b) ∨
      ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) (t : V) :
    Ã u v t {s(a,b)} = 0 := by
  simp [Ã, Å, count_singleton]
  unfold Å at h
  grind
def ā (x : V) : ὘ V → ὖ (Ὑ V)
  | [] => 0
  | y :: a => s(x,y) ::ₘ ā y a
omit [὜ V] in
lemma ŕ (a b x : V) (f : ὘ V) :
    À a (x :: f) b =
      {s(a,x)} + {s(b,(x :: f).getLast (by simp))} + ā x f := by
  induction f generalizing a x with
  | nil => simp [À, ā, Ὣ]
  | cons y f j =>
    rw [À, j x y]
    simp [ā, add_comm]
structure ĸ (u v : V) (S : Set V) (f : Ὑ V → Ὑ V) : Prop where
  ὃ (a b : V) : ((Å u v a ∧ Å u v b) ∨
    ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) → f s(a,b) = s(a,b)
  ὄ (a x : V) : (a = u ∨ a = v) → Å u v x →
    x ∈ S → f s(a,x) = s(Equiv.swap u v a,x)
  ὅ (a x : V) : (a = u ∨ a = v) → Å u v x →
    x ∉ S → f s(a,x) = s(a,x)
lemma Ż {u v x : V} {S : Set V} {f : Ὑ V → Ὑ V}
    (k : ĸ u v S f) (j : ὘ V) (h : ∀ t ∈ x :: j, Å u v t) :
    (ā x j).map f = ā x j := by
  induction j generalizing x with
  | nil => simp [ā]
  | cons y j q =>
    simp only [ā, map_cons]
    rw [k.ὃ x y (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      q (λ t A => h t (ὶ _ A))]
lemma Ο {u v x : V} (t : V) (f : ὘ V)
    (h : ∀ k ∈ x :: f, Å u v k) : Ã u v t (ā x f) = 0 := by
  induction f generalizing x with
  | nil => simp [ā, Ã]
  | cons y f j =>
    rw [ā, ← ᾅ, è,
      ń (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      j (λ k q => h k (ὶ _ q)), zero_add]
def ŗ (S : Set V) (a : ὘ (V × V)) : Prop :=
  ∀ p ∈ a, p.1 ∈ S ↔ p.2 ∈ S
lemma ů {u v : V} (D : u ≠ v) (a b : V) (G : a = u ∨ a = v)
    (F : b = u ∨ b = v) (A : ὘ V) (j : ∀ t ∈ A, Å u v t) :
    ∃ ps : ὘ (V × V),
      (∀ t, (Č ps).count t = Ã u v t (À a A b)) ∧
      ∀ (S : Set V) (f : Ὑ V → Ὑ V), ĸ u v S f → ŗ S ps →
        ∃ i : Ὓ, (À a A b).map f =
          if i then À (Equiv.swap u v a) A (Equiv.swap u v b) else À a A b := by
  cases A with
  | nil =>
    refine ⟨[], λ t => ?_, λ S f k _ => ⟨false, ?_⟩⟩
    · simp [À, Č, ń (Or.inr ⟨G, F⟩)]
    · simp [À, k.ὃ a b (Or.inr ⟨G, F⟩)]
  | cons x H =>
    let y := (x :: H).getLast (by simp)
    have K := j x (by simp)
    have J := j y (List.getLast_mem _)
    refine ⟨[(x,y)], ?_, ?_⟩
    · intro t
      rw [ŕ, è, è, ĵ D G K,
        ĵ D F J, Ο t H j]
      by_cases e : x = t <;> by_cases e' : y = t <;> simp_all [Č, y]
    · intro S f k M
      have C : x ∈ S ↔ y ∈ S := M (x,y) (by simp)
      by_cases z : x ∈ S
      · refine ⟨true, ?_⟩
        simp only [if_true, ŕ, ᾄ, map_singleton]
        rw [k.ὄ a x G K z, k.ὄ b y F J (C.mp z),
          Ż k H j]
      · refine ⟨false, ?_⟩
        simp only [Bool.false_eq_true, if_false, ŕ, ᾄ, map_singleton]
        rw [k.ὅ a x G K z, k.ὅ b y F J (λ h => z (C.mpr h)),
          Ż k H j]
def δ (u v : V) (C : ὠ (Ὗ V)) (b : ὘ (V × V)) : Prop :=
  (∀ t, (Č b).count t = Ã u v t (C.edges : ὖ (Ὑ V))) ∧
  ∀ (S : Set V) (f : Ὑ V → Ὑ V), ĸ u v S f → ŗ S b →
    ∃ C' : ὠ (Ὗ V), C'.length = C.length ∧
      (C'.edges : ὖ (Ὑ V)) = (C.edges : ὖ (Ὑ V)).map f
lemma Ğ {u v a b : V} (J : u ≠ v)
    (ὑ : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) (C : ὠ (Ὗ V))
    (ᾔ : a ∈ C.walk.support) : ∃ M, δ u v C M := by
  have U : a = u ∨ a = v := by tauto
  have ᾏ : b = u ∨ b = v := by tauto
  have G : Equiv.swap u v a = b := by rcases ὑ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have H : Equiv.swap u v b = a := by rcases ὑ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  obtain ⟨T, N, ᾎ, P, K, _⟩ := í C a ᾔ
  by_cases D : b ∈ T
  · obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp D
    have R : ∀ t ∈ A, Å u v t := by
      simp [ά] at N
      unfold Å
      grind
    have Q : ∀ t ∈ B, Å u v t := by
      simp [ά] at N
      unfold Å
      grind
    obtain ⟨M, X, W⟩ := ů J a b U ᾏ A R
    obtain ⟨ᾑ, ᾒ, ᾐ⟩ := ů J b a ᾏ U B Q
    rw [á] at K
    refine ⟨M ++ ᾑ, ?_, ?_⟩
    · intro t
      rw [K, è, ← X, ← ᾒ]
      simp [Č]
    · intro S f F comp
      obtain ⟨i, Z⟩ := W S f F (λ p h => comp p (List.mem_append_left _ h))
      obtain ⟨j, ᾓ⟩ := ᾐ S f F (λ p h => comp p (List.mem_append_right _ h))
      obtain ⟨ᾍ, Y, ᾌ⟩ := Κ a b A B N ᾎ i j
      refine ⟨ᾍ, Y.trans P.symm, ?_⟩
      rw [K, ᾄ, Z, ᾓ, G, H, ᾌ]
  · have ext : ∀ t ∈ T, Å u v t := by
      have := (὾.mp N).1
      unfold Å
      grind
    obtain ⟨M, X, W⟩ := ů J a a U U T ext
    refine ⟨M, λ t => K ▸ X t, ?_⟩
    intro S f F comp
    obtain ⟨i, Z⟩ := W S f F comp
    rw [K, Z, G]
    cases i with
    | false => exact ⟨C, rfl, K⟩
    | true =>
      obtain ⟨ᾍ, Y, ᾌ⟩ := ã b T
        (὾.mpr ⟨D, (὾.mp N).2⟩) ᾎ
      exact ⟨ᾍ, Y.trans P.symm, ᾌ⟩
lemma ϣ {u v : V} (z : u ≠ v) (C : ὠ (Ὗ V)) :
    ∃ ps, δ u v C ps := by
  by_cases B : u ∈ C.walk.support
  · exact Ğ z (Or.inl ⟨rfl,rfl⟩) C B
  by_cases A : v ∈ C.walk.support
  · exact Ğ z (Or.inr ⟨rfl,rfl⟩) C A
  have j (a b : V) (h : s(a,b) ∈ C.edges) : Å u v a ∧ Å u v b := by
    have := C.walk.fst_mem_support_of_mem_edges h
    have := C.walk.snd_mem_support_of_mem_edges h
    unfold Å
    grind
  refine ⟨[], ?_, ?_⟩
  · intro t
    have h₁ : s(u,t) ∉ C.edges := λ h => (j _ _ h).1.1 rfl
    have h₂ : s(v,t) ∉ C.edges := λ h => (j _ _ h).1.2 rfl
    simp [Č, Ã, h₁, h₂]
  · intro S f q _
    refine ⟨C, rfl, ?_⟩
    conv_lhs => rw [← Multiset.map_id (C.edges : ὖ (Ὑ V))]
    apply Multiset.map_congr rfl
    intro e D
    induction e using Ὤ with
    | h a b => exact (q.ὃ _ _ (Or.inl (j _ _ D))).symm
end
section
def ę {V D : Type*} (q : D → V) (k : D → D)
    (inv : Function.Involutive k) (z : ∀ d, k d ≠ d) : ὞ (V ⊕ D) where
  Adj a b := match a, b with
    | .inl _, .inl _ => False
    | .inl x, .inr d | .inr d, .inl x => q d = x
    | .inr c, .inr d => k c = d
  symm := by
    constructor
    rintro (_ | a) (_ | b) h <;> try exact h
    change k a = b at h
    subst b
    exact inv a
  loopless := by
    constructor
    rintro (_ | d)
    · exact id
    · exact z d
lemma ϗ {V D : Type*} [Ὕ V] [Ὕ D] [὜ V]
    (k : D → V) (B : D → D) (inv : Function.Involutive B)
    (E : ∀ d, B d ≠ d)
    (count : V → ℕ) (N : ∀ v, count v = (Finset.univ.filter (k · = v)).card)
    (C : ∀ v, count v ≤ 2) (w : V) (L : count w = 1) :
    ∃ z : V, z ≠ w ∧ count z = 1 ∧ ∃ S : Set V,
      (∀ d, k d ∈ S ↔ k (B d) ∈ S) ∧
      ∀ x, count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  let G := ę k B inv E
  have left (v : V) : G.degree (.inl v) = count v := by
    have h : G.neighborFinset (.inl v) =
        (Finset.univ.filter (k · = v)).map (Ὢ) := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, ę]
    rw [← G.card_neighborFinset_eq_degree, h, Finset.card_map, ← N]
  have right (d : D) : G.degree (.inr d) = 2 := by
    have h : G.neighborFinset (.inr d) = {Sum.inl (k d), Sum.inr (B d)} := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, ę, eq_comm]
    rw [← G.card_neighborFinset_eq_degree, h]
    simp
  have P : ∀ v, G.degree v ≤ 2 := by
    rintro (x | d)
    · exact (left x).trans_le (C x)
    · exact (right d).le
  obtain ⟨y, ⟨H, M, J⟩, unique⟩ := Ű G P (.inl w) ((left w).trans L)
  cases y with
  | inr d => simp [right] at J
  | inl z =>
    refine ⟨z, λ h => H (ὥ Sum.inl h), (left z).symm.trans J,
      {x | G.Reachable (.inl w) (.inl x)}, ?_, ?_⟩
    · intro d
      have h₁ : G.Adj (.inl (k d)) (.inr d) := rfl
      have h₂ : G.Adj (.inr d) (.inr (B d)) := rfl
      have h₃ : G.Adj (.inr (B d)) (.inl (k (B d))) := rfl
      have h := (h₁.reachable.trans h₂.reachable).trans h₃.reachable
      exact ⟨(·.trans h), (·.trans h.symm)⟩
    · intro x K
      constructor
      · intro h
        by_cases e : x = w
        · exact Or.inl e
        · exact Or.inr (Sum.inl.inj (unique (.inl x) ⟨λ q => e (Sum.inl.inj q), h,
              (left x).trans K⟩))
      · rintro (rfl | rfl)
        · exact Reachable.rfl
        · exact M
def Ϡ {V : Type*} (b : ὘ (V × V)) (d : ᾋ b.length × Ὓ) : V :=
  if d.2 then b[d.1].1 else b[d.1].2
lemma Ϯ {V : Type*} [὜ V] (j : ὘ (V × V)) (v : V) :
    (Finset.univ.filter (λ d => Ϡ j d = v)).card = (Č j).count v := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  induction j with
  | nil => simp [Č]
  | cons p k q =>
    erw [Fin.sum_univ_succ (n := k.length) (λ x => ∑ y : Ὓ, if Ϡ (p :: k) (x, y) = v then 1 else 0)]
    simp only [Ϡ, Fin.getElem_fin, List.getElem_cons_succ, Fin.val_succ,
      Fin.val_zero, List.getElem_cons_zero] at q ⊢
    rw [q]
    by_cases h₁ : p.1 = v <;> by_cases h₂ : p.2 = v <;>
      simp [Č, h₁, h₂] <;> omega
lemma Ų {V : Type*} [Ὕ V] [὜ V] (j : ὘ (V × V))
    (q : ∀ x, (Č j).count x ≤ 2) (w : V) (B : (Č j).count w = 1) :
    ∃ z, z ≠ w ∧ (Č j).count z = 1 ∧ ∃ S : Set V,
      (∀ p ∈ j, p.1 ∈ S ↔ p.2 ∈ S) ∧
      ∀ x, (Č j).count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  let k (d : ᾋ j.length × Ὓ) := (d.1, !d.2)
  obtain ⟨z, v, A, S, D, C⟩ := ϗ (Ϡ j) k
    (by rintro ⟨i,b⟩; cases b <;> rfl)
    (by rintro ⟨i,b⟩; cases b <;> simp [k]) _ (λ x => (Ϯ j x).symm)
    q w B
  refine ⟨z, v, A, S, ?_, C⟩
  intro p h
  obtain ⟨i, G, rfl⟩ := List.getElem_of_mem h
  exact D (⟨i, G⟩, true)
variable {V : Type*} [὜ V]
lemma ϛ {u v : V} (A : u ≠ v) (P : Ë V) :
    ∃ k : ὘ (V × V), (∀ x, (Č k).count x = Ã u v x (Â P)) ∧
      ∀ (S : Set V) (f : Ὑ V → Ὑ V), ĸ u v S f → ŗ S k →
        ∃ z : Ë V, z.map ὡ = P.map ὡ ∧
          Â z = (Â P).map f := by
  induction P using ὰ with
  | empty => exact ⟨[], by simp [Č, Ã, Â], λ _ _ _ _ => ⟨0, by simp, by simp [Â]⟩⟩
  | cons C P K =>
    obtain ⟨k, N, J⟩ := ϣ A C
    obtain ⟨G, M, H⟩ := K
    refine ⟨k ++ G, ?_, ?_⟩
    · intro x
      simp only [Â, cons_bind, è, ← N, show Ã u v x
        (P.bind λ c => (c.edges : ὖ (Ὑ V))) = (Č G).count x from (M x).symm]
      simp [Č]
    · intro S f j comp
      obtain ⟨Q, D, F⟩ := J S f j (λ p h => comp p (List.mem_append_left _ h))
      obtain ⟨z, B, E⟩ := H S f j (λ p h => comp p (List.mem_append_right _ h))
      exact ⟨Q ::ₘ z, by simp [D, B], by
        simp only [Â, cons_bind, ᾄ] at *
        rw [F, E]⟩
noncomputable def ß (u v : V) (S : Set V) (e : Ὑ V) : Ὑ V := by
  exact if ∃ x ∈ e, Å u v x ∧ x ∈ S then e.map (Equiv.swap u v) else e
lemma ü (u v : V) (S : Set V) : ĸ u v S (ß u v S) := by
  constructor
  · intro a b h
    rcases h with ⟨d, q⟩ | ⟨d, q⟩
    · simp [ß, Ὥ d.1 d.2, Ὥ q.1 q.2]
    · rcases d with rfl | rfl <;> rcases q with rfl | rfl <;> simp [ß, Å]
  · intro a x d j A
    rw [ß, if_pos ⟨x, Sym2.mem_mk_right .., j, A⟩, Sym2.map_mk,
      Ὥ j.1 j.2]
  · intro a x d j A
    rw [ß, if_neg]
    rintro ⟨t, C, z, B⟩
    rcases Sym2.mem_iff.mp C with rfl | rfl
    · rcases d with rfl | rfl <;> simp [Å] at z
    · exact A B
lemma Ė (u v : V) (S : Set V) :
    Function.Involutive (ß u v S) := by
  let g := Equiv.swap u v
  have k (x : V) : Å u v (g x) ↔ Å u v x := by
    by_cases e : x = u
    · simp [g, e, Å]
    by_cases D : x = v
    · simp [g, D, Å]
    simp [g, Ὥ e D]
  intro e
  let z (e : Ὑ V) := ∃ x ∈ e, Å u v x ∧ x ∈ S
  have H : z (e.map g) ↔ z e := by
    constructor
    · rintro ⟨x, B, A, C⟩
      obtain ⟨y, G, rfl⟩ := Sym2.mem_map.mp B
      have h := (k y).mp A
      exact ⟨y, G, h, by simpa [g, Ὥ h.1 h.2] using C⟩
    · rintro ⟨x, B, A, C⟩
      exact ⟨x, Sym2.mem_map.mpr ⟨x, B, Ὥ A.1 A.2⟩, A, C⟩
  by_cases h : z e
  · have j : ß u v S e = e.map g := if_pos h
    rw [j, ß, if_pos (H.mpr h)]
    induction e using Ὤ with
    | h a b => simp [g]
  · have j : ß u v S e = e := if_neg h
    rw [j, j]
lemma İ {u v : V} (S : Set V) (E : ὖ (Ὑ V)) (e : Ὑ V) :
    (E.map (ß u v S)).count e = E.count (ß u v S e) := by
  let f := ß u v S
  have inv := Ė u v S
  exact (ὥ (λ k => (E.map f).count k) (inv e)).symm.trans
    (count_map_eq_count' f E inv.injective (f e))
lemma ž {u v : V} (E : ὖ (Ὑ V)) (G : E.Nodup)
    (S T : Set V) (A : ∀ x, Ã u v x E = 1 → (x ∈ S ↔ x ∈ T)) :
    E.map (ß u v S) = E.map (ß u v T) := by
  let D := ü u v S
  let C := ü u v T
  have k (a x : V) (j : a = u ∨ a = v) (z : Å u v x) :
      E.count (ß u v S s(a,x)) = E.count (ß u v T s(a,x)) := by
    by_cases e : Ã u v x E = 1
    · by_cases h : x ∈ S
      · rw [D.ὄ _ _ j z h, C.ὄ _ _ j z ((A x e).mp h)]
      · rw [D.ὅ _ _ j z h, C.ὅ _ _ j z (λ K => h ((A x e).mpr K))]
    · have h₁ := Ὧ.mp G s(u,x)
      have h₂ := Ὧ.mp G s(v,x)
      simp [Ã, z] at e
      have eq : E.count s(u,x) = E.count s(v,x) := by omega
      by_cases J : x ∈ S <;> by_cases H : x ∈ T <;>
        simp only [D.ὄ _ _ j z, C.ὄ _ _ j z, D.ὅ _ _ j z,
          C.ὅ _ _ j z, J, H, not_false_eq_true] <;>
        rcases j with rfl | rfl <;> simp_all
  ext e
  rw [İ, İ]
  induction e using Ὤ with
  | h a b =>
    by_cases j : Å u v a <;> by_cases F : Å u v b
    · rw [D.ὃ _ _ (Or.inl ⟨j,F⟩), C.ὃ _ _ (Or.inl ⟨j,F⟩)]
    · rw [Ὣ (a := a)]
      exact k b a (by unfold Å at F; tauto) j
    · exact k a b (by unfold Å at j; tauto) F
    · have B : (a = u ∨ a = v) ∧ (b = u ∨ b = v) := by unfold Å at *; tauto
      rw [D.ὃ _ _ (Or.inr B), C.ὃ _ _ (Or.inr B)]
lemma η [Ὕ V] {u v : V} (F : u ≠ v) (P : Ë V)
    (q : (Â P).Nodup) (w : V) (L : Ã u v w (Â P) = 1) :
    ∃ z, z ≠ w ∧ Ã u v z (Â P) = 1 ∧
      ∃ C : Ë V, (Â C).Nodup ∧ C.map ὡ = P.map ὡ ∧
        Â C = (Â P).map (ß u v {w,z}) := by
  obtain ⟨G, D, M⟩ := ϛ F P
  have A (x : V) : (Č G).count x ≤ 2 := by
    rw [D, Ã]
    have h₁ := Ὧ.mp q s(u,x)
    have h₂ := Ὧ.mp q s(v,x)
    split <;> omega
  obtain ⟨z, E, J, S, comp, B⟩ := Ų G A w ((D w).trans L)
  obtain ⟨C, Q, H⟩ := M S _ (ü u v S) comp
  refine ⟨z, E, (D z).symm.trans J, C, ?_, Q, H.trans ?_⟩
  · rw [H, nodup_map_iff_of_injective (Ė u v S).injective]
    exact q
  · apply ž _ q
    intro x K
    simpa using B x ((D x).trans K)
end
section
variable {V : Type*} [Ὕ V] [὜ V]
lemma Ω (a b : V) :
    (é V).count s(a,b) = if a = b then 0 else 1 := by
  by_cases h : a = b
  · simp [é, h]
  · rw [if_neg h]
    exact Ὦ.mp (Ὗ V).edgeFinset.nodup _ (mem_edgeFinset.mpr h)
lemma ϱ (u v : V) (S : Set V) : (é V).map (ß u v S) = é V := by
  apply Multiset.ext.mpr
  intro e
  rw [İ]
  induction e using Ὤ with
  | h a b =>
    rw [ß]
    split
    · simp [Sym2.map_mk, Ω]
    · rfl
lemma ϔ {u v : V} (C : u ≠ v) (P : Ë V) (E : ὖ (Ὑ V))
    (full : Â P + E ∈ Æ V) (w : V) (G : Ã u v w E = 1) :
    ∃ z, z ≠ w ∧ Ã u v z E = 1 ∧ ∃ A : Ë V,
      A.map ὡ = P.map ὡ ∧ Â A + E.map (ß u v {w,z}) ∈ Æ V := by
  have full : Â P + E = é V := full
  have q : (Â P).Nodup := Ὧ.mpr λ e => by
    have h := Ὧ.mp (Ὗ V).edgeFinset.nodup e
    change (é V).count e ≤ 1 at h; rw [← full, count_add] at h; omega
  have j (x : V) : Ã u v x E = 1 ↔ Ã u v x (Â P) = 1 := by
    by_cases B : Å u v x
    · have h := ὥ (Ã u v x) full; rw [è] at h
      have ht : Ã u v x (é V) = 2 := by simp [Ã, B, Ω, Ne.symm B.1, Ne.symm B.2]
      omega
    · simp [Ã, B]
  obtain ⟨z, D, K, A, _, J, H⟩ := η C P q w ((j w).mp G)
  exact ⟨z, D, (j z).mpr K, A, J, by change Â A + _ = é V; rw [H, ← ᾄ, full, ϱ]⟩
end
abbrev Ö {n : ℕ} (P : Ë (ᾋ n)) := IsCycleDecomposition (Ὗ (ᾋ n)) P
abbrev Ô (n : ℕ) (m : ὖ ℕ) : Prop :=
  ∃ C : ὖ (ὠ (Ὗ (ᾋ n))),
    Ö C ∧ lengths C = m
abbrev Ĺ (n : ℕ) (m : ὖ ℕ) : Prop := ∀ x ∈ m, 3 ≤ x ∧ x ≤ n
abbrev Ş (n : ℕ) (m : ὖ ℕ) : Prop :=
  (m.filter (λ x => 6 ≤ x ∧ x < n)).card ≤ 1 ∧
  (3 ≤ m.count 5 → 2 * m.count 4 + 6 ≤ n) ∧
  (2 ≤ m.count 5 → 3 * m.count 3 + 10 ≤ n) ∧
  (1 ≤ m.count 4 → 1 ≤ m.count 5 → 3 * m.count 3 + 9 ≤ n) ∧
  (1 ≤ m.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → m.count x = 0) ∧
  (1 ≤ m.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → m.count x = 0)
inductive ķ (n : ℕ) (r : ὖ ℕ) : ὖ ℕ → ὖ ℕ → Prop
  | ἴ (a b : ℕ) (ha : 3 ≤ a) (hab : a + 1 ≤ b) (hb : b < n)
      (overlap : n + 2 ≤ a + 1 + b) :
      ķ n r ((a + 1) ::ₘ b ::ₘ r) (a ::ₘ (b + 1) ::ₘ r)
  | ἰ (a b : ℕ) (ha : 3 ≤ a) (hab : 3 + a ≤ b) (hb : b < n)
      (room : 3 + a + b ≤ n + 1) :
      ķ n r ((3 + a) ::ₘ b ::ₘ r) (3 ::ₘ a ::ₘ b ::ₘ r)
  | ἵ (b : ℕ) (hb : b + 4 = n) :
      ķ n r (5 ::ₘ b ::ₘ r) (4 ::ₘ (b + 1) ::ₘ r)
  | ἱ (ἶ : n < 2 * r.count 4 + 6) :
      ķ n r (5 ::ₘ 5 ::ₘ 5 ::ₘ r) (4 ::ₘ 4 ::ₘ 4 ::ₘ 3 ::ₘ r)
  | ἲ (ἶ : n < 3 * r.count 3 + 10) :
      ķ n r (5 ::ₘ 5 ::ₘ r) (4 ::ₘ 3 ::ₘ 3 ::ₘ r)
  | ἳ (ἶ : n < 3 * r.count 3 + 9) :
      ķ n r (4 ::ₘ 5 ::ₘ r) (3 ::ₘ 3 ::ₘ 3 ::ₘ r)
lemma ϓ {p : ℕ → Prop} [DecidablePred p] {m : ὖ ℕ}
    (h : 1 < (m.filter p).card) :
    ∃ x y r, p x ∧ p y ∧ x ≤ y ∧ m = x ::ₘ y ::ₘ r := by
  obtain ⟨x, u⟩ := card_pos_iff_exists_mem.mp (by omega : 0 < (m.filter p).card)
  obtain ⟨u, j⟩ := mem_filter.mp u
  obtain ⟨s, rfl⟩ := exists_cons_of_mem u
  simp [j] at h
  obtain ⟨y, k⟩ := card_pos_iff_exists_mem.mp (by omega : 0 < (s.filter p).card)
  obtain ⟨k, v⟩ := mem_filter.mp k
  obtain ⟨r, rfl⟩ := exists_cons_of_mem k
  rcases le_total x y with q | hyx
  · exact ⟨x, y, r, j, v, q, rfl⟩
  · exact ⟨y, x, r, v, j, hyx, cons_swap ..⟩
lemma Ÿ {m : ὖ ℕ} {x : ℕ} (h : 0 < m.count x) :
    ∃ r, m = x ::ₘ r := exists_cons_of_mem (count_pos.mp h)
lemma ϝ {n k x : ℕ} {m : ὖ ℕ} (hn : 15 ≤ n)
    (C : 0 < m.count k) (B : 0 < m.count x) (j : x < n)
    (h : (k = 4 ∧ n ≤ x + 2) ∨ (k = 5 ∧ n ≤ x + 4)) :
    ∃ r m', ķ n r m m' := by
  have z : x ≠ k := by rcases h with h | h <;> omega
  obtain ⟨s, rfl⟩ := Ÿ C
  simp [z] at B
  obtain ⟨r, rfl⟩ := Ÿ B
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact ⟨_, _, .ἴ 3 x (by decide) (by omega) j (by omega)⟩
  · by_cases A : x + 4 = n
    · exact ⟨_, _, .ἵ x A⟩
    · exact ⟨_, _, .ἴ 4 x (by decide) (by omega) j (by omega)⟩
lemma Ζ {n : ℕ} (z : 15 ≤ n) (m : ὖ ℕ) :
    Ş n m ∨ ∃ r m', ķ n r m m' := by
  by_cases q : Ş n m
  · exact Or.inl q
  right
  unfold Ş at q
  push +distrib Not at q
  rcases q with h | ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, A, h⟩ | ⟨j, x, h, k, v⟩ | ⟨j, x, h, k, v⟩
  · obtain ⟨x, y, r, ⟨v, _⟩, ⟨_, hy⟩, hxy, rfl⟩ := ϓ h
    by_cases B : n + 2 ≤ x + y
    · obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
      exact ⟨_, _, .ἴ a y (by omega) hxy hy B⟩
    · obtain ⟨a, rfl⟩ : ∃ a, x = 3 + a := ⟨x - 3, by omega⟩
      exact ⟨_, _, .ἰ a y (by omega) hxy hy (by omega)⟩
  · obtain ⟨s, rfl⟩ := Ÿ (by omega : 0 < m.count 5)
    simp at j h
    obtain ⟨t, rfl⟩ := Ÿ (by omega : 0 < s.count 5)
    simp at j h
    obtain ⟨r, rfl⟩ := Ÿ (by omega : 0 < t.count 5)
    exact ⟨_, _, .ἱ (by simpa using h)⟩
  · obtain ⟨s, rfl⟩ := Ÿ (by omega : 0 < m.count 5)
    simp at j h
    obtain ⟨r, rfl⟩ := Ÿ (by omega : 0 < s.count 5)
    exact ⟨_, _, .ἲ (by simpa using h)⟩
  · obtain ⟨s, rfl⟩ := Ÿ j
    simp at A h
    obtain ⟨r, rfl⟩ := Ÿ A
    exact ⟨_, _, .ἳ (by simpa using h)⟩
  · exact ϝ z j (by omega) k (Or.inl ⟨rfl, h⟩)
  · exact ϝ z j (by omega) k (Or.inr ⟨rfl, h⟩)
abbrev ϶ := Prod.Lex (· < · : ℕ → ℕ → Prop) (· < · : ℕ → ℕ → Prop)
def Ϝ (n : ℕ) (m : ὖ ℕ) : ℕ × ℕ :=
  ((m.map (λ x => x - 1)).sum, (m.map (λ x => x * (n - x))).sum)
lemma ἐ {a b n : ℕ} (hab : a < b) (hb : b < n) :
    a * (n - a) + (b + 1) * (n - (b + 1)) <
      (a + 1) * (n - (a + 1)) + b * (n - b) := by
  have h₁ : n - a = n - (a + 1) + 1 := by omega
  have h₂ : n - b = n - (b + 1) + 1 := by omega
  have h₃ : n - (a + 1) + a = n - (b + 1) + b := by omega
  rw [h₁, h₂]
  nlinarith
lemma ŷ {a b n : ℕ} (r : ὖ ℕ)
    (ha : 1 ≤ a) (f : a < b) (k : b < n) :
    ϶ (Ϝ n (a ::ₘ (b + 1) ::ₘ r)) (Ϝ n ((a + 1) ::ₘ b ::ₘ r)) := by
  simp only [Ϝ, Multiset.map_cons, sum_cons, Nat.add_sub_cancel]
  have j : a - 1 + (b + (r.map (λ x => x - 1)).sum) =
      a + (b - 1 + (r.map (λ x => x - 1)).sum) := by omega
  rw [j]
  apply Prod.Lex.right
  have := ἐ f k
  omega
lemma ķ.Ἦ {n : ℕ} {r m j : ὖ ℕ} (hn : 15 ≤ n)
    (h : ķ n r m j) : ϶ (Ϝ n j) (Ϝ n m) := by
  cases h with
  | ἴ a b ha hab hb _ => exact ŷ r (by omega) (by omega) hb
  | ἵ b hb => exact ŷ (a := 4) r (by decide) (by omega) (by omega)
  | _ =>
    apply Prod.Lex.left
    simp
    omega
lemma ķ.Ἧ {n : ℕ} {r m f : ὖ ℕ} (hn : 15 ≤ n)
    (h : ķ n r m f) (hb : Ĺ n m) : Ĺ n f ∧ f.sum = m.sum := by
  cases h <;> simp [Ĺ] at * <;> grind
def μ : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n → ∀ r m m', ķ n r m m' →
    Ô n m' → Ô n m
abbrev ì := ∀ (n : ℕ), Odd n → 15 ≤ n →
  (∀ m, Ĺ n m → m.sum = n.choose 2 → Ş n m → Ô n m) →
  ∀ m, Ĺ n m → m.sum = n.choose 2 → Ô n m
lemma Ρ (k : μ) :
    ì := by
  intro n q z j
  have p (m : ὖ ℕ) (D : Ĺ n m) (C : m.sum = n.choose 2) :
      Ô n m := by
    induction m using (InvImage.wf (Ϝ n)
      (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf).induction with
    | h m E =>
      obtain ha | ⟨r, m', h⟩ := Ζ z m
      · exact j m D C ha
      · obtain ⟨B, A⟩ := h.Ἧ z D
        exact k n q z r m m' h (E m' (h.Ἦ z) B (A.trans C))
  exact p
abbrev Ì (n : ℕ) := ὠ (Ὗ (ᾋ n))
def Á {n : ℕ} (c : Ì n) : ὗ (ᾋ n) :=
  c.walk.support.tail.toFinset
@[simp] theorem ϐ {n : ℕ} (c : Ì n) : (Á c).card = c.length := by
  rw [Á, ὴ c.isCycle.support_nodup,
    List.length_tail, c.walk.length_support, Nat.add_sub_cancel]
  rfl
lemma Ŏ {n : ℕ} (a b : Ì n) :
    a.length + b.length ≤ n + ((Á a) ∩ (Á b)).card := by
  have h := Finset.card_union_add_card_inter (Á a) (Á b)
  have j := Finset.card_le_univ (Á a ∪ Á b)
  simp only [Fintype.card_fin, ϐ] at j h
  omega
def ħ {n : ℕ} (C : ὖ (Ì n)) (v : ᾋ n) : ℕ :=
  (C.map (λ c => if v ∈ Á c then 1 else 0)).sum
lemma ϸ {n : ℕ} (C : ὖ (Ì n)) :
    ∑ v, ħ C v = (lengths C).sum := by
  induction C using ὰ with
  | empty => simp [ħ, lengths]
  | cons c C j =>
    have k : (∑ v : ᾋ n, if v ∈ Á c then 1 else 0 : ℕ) = c.length := by
      simp
    simpa only [ħ, lengths, Multiset.map_cons, sum_cons, ό, k] using
      ὥ (c.length + ·) j
lemma Ě {n k : ℕ} (C : ὖ (Ì n))
    (h : n * k < (lengths C).sum) : ∃ v, k < ħ C v := by
  by_contra! hnone
  have d := Finset.sum_le_sum (s := Finset.univ) (λ (v : ᾋ n) _ => hnone v)
  rw [ϸ] at d
  simp at d
  omega
def æ {n : ℕ} (k : ℕ) (C : ὖ (Ì n)) := C.filter (λ c => c.length = k)
lemma û {n : ℕ} (k : ℕ) (C : ὖ (Ì n)) :
    (lengths (æ k C)).sum = k * (lengths C).count k := by
  induction C using ὰ with
  | empty => simp [æ, lengths]
  | cons c C j =>
    by_cases f : c.length = k
    · simpa [æ, lengths, f, Nat.mul_add, Nat.add_comm] using
        ὥ (k + ·) j
    · simpa [æ, lengths, f, Ne.symm f] using j
lemma ó {n k : ℕ} {C : ὖ (Ì n)} {r : ὖ ℕ}
    (h : lengths C = k ::ₘ r) :
    ∃ c P, C = c ::ₘ P ∧ c.length = k ∧ lengths P = r := by
  obtain ⟨c, j, f, d⟩ := (map_eq_cons ὡ C r k).mpr h
  exact ⟨c, C.erase c, (cons_erase j).symm, f, d⟩
lemma Ϟ {n : ℕ} (k : ℕ) (v : ᾋ n) (A : Ì n)
    (P : ὖ (Ì n)) :
    ħ (æ k (A ::ₘ P)) v =
      (if A.length = k ∧ v ∈ Á A then 1 else 0) + ħ (æ k P) v := by
  by_cases d : A.length = k <;> simp [æ, ħ, d]
lemma ϩ {n k : ℕ} (v : ᾋ n) (C : ὖ (Ì n))
    (h : 0 < ħ (æ k C) v) : ∃ a ∈ C, a.length = k ∧ v ∈ Á a := by
  induction C using ὰ with
  | empty => simp [æ, ħ] at h
  | cons a P A =>
    by_cases q : a.length = k ∧ v ∈ Á a
    · exact ⟨a, mem_cons_self .., q⟩
    · rw [Ϟ, if_neg q, zero_add] at h
      obtain ⟨b, B, j⟩ := A h
      exact ⟨b, mem_cons_of_mem B, j⟩
lemma Ą {n k t : ℕ} {C : ὖ (Ì n)} {r : ὖ ℕ}
    {v : ᾋ n} (A : lengths C = k ::ₘ r) (z : t + 1 ≤ ħ (æ k C) v) :
    ∃ a P, C = a ::ₘ P ∧ a.length = k ∧ lengths P = r ∧
      v ∈ Á a ∧ t ≤ ħ (æ k P) v := by
  obtain ⟨a, B, d, q⟩ := ϩ v C (by omega : 0 < ħ (æ k C) v)
  obtain ⟨P, rfl⟩ := exists_cons_of_mem B
  have j : lengths P = r := by simpa [lengths, d] using A
  rw [Ϟ, if_pos ⟨d, q⟩] at z
  exact ⟨a, P, rfl, d, j, q, by omega⟩
structure ν (n : ℕ) : Prop where
  ἴ (P : ὖ (Ì n)) (a b : Ì n) :
    Ö (a ::ₘ b ::ₘ P) → a.length + 2 ≤ b.length →
    2 ≤ (Á a ∩ Á b).card →
    Ô n ((a.length + 1) ::ₘ (b.length - 1) ::ₘ lengths P)
  ἰ (r : ὖ ℕ) (a b : ℕ) :
    3 ≤ a → 3 + a ≤ b → b < n → 3 + a + b ≤ n + 1 →
    Ô n (3 ::ₘ a ::ₘ b ::ₘ r) → Ô n ((3 + a) ::ₘ b ::ₘ r)
  flower (P : ὖ (Ì n)) (a b : Ì n) :
    Ö (a ::ₘ b ::ₘ P) → a.length = 4 → b.length + 3 = n →
    (Á a ∩ Á b).card = 1 →
    Ô n (5 ::ₘ (b.length - 1) ::ₘ lengths P)
  ἱ (P : ὖ (Ì n)) (a b c d : Ì n) (v : ᾋ n) :
    Ö (a ::ₘ b ::ₘ c ::ₘ d ::ₘ P) →
    a.length = 4 → b.length = 4 → c.length = 4 → d.length = 3 →
    v ∈ Á a → v ∈ Á b → v ∈ Á c →
    Ô n (5 ::ₘ 5 ::ₘ 5 ::ₘ lengths P)
  ἲ (P : ὖ (Ì n)) (a b c : Ì n) (v : ᾋ n) :
    Ö (a ::ₘ b ::ₘ c ::ₘ P) → a.length = 4 → b.length = 3 → c.length = 3 →
    v ∈ Á b → (v ∈ Á a ∨ v ∈ Á c) →
    Ô n (5 ::ₘ 5 ::ₘ lengths P)
  ἳ (P : ὖ (Ì n)) (a b c : Ì n) (v : ᾋ n) :
    Ö (a ::ₘ b ::ₘ c ::ₘ P) → a.length = 3 → b.length = 3 → c.length = 3 →
    v ∈ Á a → v ∈ Á b → Ô n (4 ::ₘ 5 ::ₘ lengths P)
lemma ŀ (j : ∀ n, Odd n → 15 ≤ n → ν n) :
    ì := by
  apply Ρ
  intro n Z ᾐ r m m' h q
  have L := j n Z ᾐ
  cases h with
  | ἴ a b _ hab _ hover =>
    obtain ⟨C, J, H⟩ := q
    obtain ⟨A, S, rfl, G, X⟩ := ó H
    obtain ⟨B, P, rfl, D, Q⟩ := ó X
    have K := Ŏ A B
    simpa [G, D, Q] using L.ἴ P A B J (by omega) (by omega)
  | ἰ a b ha hab hb room => exact L.ἰ r a b ha hab hb room q
  | ἵ b hb =>
    obtain ⟨C, J, H⟩ := q
    obtain ⟨A, S, rfl, G, X⟩ := ó H
    obtain ⟨B, P, rfl, D, Q⟩ := ó X
    have K := Ŏ A B
    by_cases ᾌ : 2 ≤ (Á A ∩ Á B).card
    · simpa [G, D, Q] using L.ἴ P A B J (by omega) ᾌ
    · simpa [D, Q] using L.flower P A B J G (by omega) (by omega)
  | ἱ ἶ =>
    obtain ⟨C, J, H⟩ := q
    obtain ⟨v, N⟩ := Ě (k := 2) (æ 4 C) (by
      rw [û, H]
      simp
      omega)
    obtain ⟨A, S, rfl, G, X, V, ᾏ⟩ := Ą H N
    obtain ⟨B, T, rfl, D, W, R, ᾎ⟩ := Ą X ᾏ
    obtain ⟨E, U, rfl, Y, ᾑ, ᾍ, _⟩ := Ą W ᾎ
    obtain ⟨F, P, rfl, ᾒ, rfl⟩ := ó ᾑ
    exact L.ἱ P A B E F v J G D Y ᾒ V R ᾍ
  | ἲ ἶ =>
    obtain ⟨C, J, H⟩ := q
    obtain ⟨A, P, rfl, G, Q⟩ := ó H
    obtain ⟨v, N⟩ := Ě (k := 1) (A ::ₘ æ 3 P) (by
      rw [show lengths (A ::ₘ æ 3 P) = A.length ::ₘ lengths (æ 3 P) from
        Multiset.map_cons ..]
      rw [sum_cons, û, G, Q]
      simp
      omega)
    rw [show ħ (A ::ₘ æ 3 P) v = (if v ∈ Á A then 1 else 0) +
        ħ (æ 3 P) v by simp [ħ]] at N
    by_cases V : v ∈ Á A
    · rw [if_pos V] at N
      obtain ⟨B, T, rfl, D, W, R, _⟩ := Ą (t := 0) (v := v) Q (by omega)
      obtain ⟨E, U, rfl, Y, rfl⟩ := ó W
      exact L.ἲ U A B E v J G D Y R (Or.inl V)
    · rw [if_neg V, zero_add] at N
      obtain ⟨B, T, rfl, D, W, R, ᾎ⟩ := Ą Q N
      obtain ⟨E, U, rfl, Y, rfl, ᾍ, _⟩ := Ą W ᾎ
      exact L.ἲ U A B E v J G D Y R (Or.inr ᾍ)
  | ἳ ἶ =>
    obtain ⟨C, J, H⟩ := q
    obtain ⟨v, N⟩ := Ě (k := 1) (æ 3 C) (by
      rw [û, H]
      simp
      omega)
    obtain ⟨A, S, rfl, G, X, V, ᾏ⟩ := Ą H N
    obtain ⟨B, T, rfl, D, W, R, _⟩ := Ą X ᾏ
    obtain ⟨E, P, rfl, Y, rfl⟩ := ó W
    exact L.ἳ P A B E v J G D Y V R
lemma Í {n : ℕ} (P : Ë (ᾋ n)) :
    Ö P ↔ Â P ∈ Æ (ᾋ n) := by
  change IsCycleDecomposition (Ὗ (ᾋ n)) P ↔ Â P = é (ᾋ n)
  have A (e : Ὑ (ᾋ n)) (Q : Ë (ᾋ n)) : (Â Q).count e = (Q.filter λ c => e ∈ c.edges).card := by
    induction Q using ὰ with
    | empty => simp [Â]
    | cons C Q E =>
      rw [show Â (C ::ₘ Q) = (C.edges : ὖ (Ὑ (ᾋ n))) + Â Q by simp [Â], count_add, E]
      by_cases h : e ∈ C.edges
      · rw [show (C.edges : ὖ (Ὑ (ᾋ n))).count e = 1 from Ὦ.mp (Multiset.coe_nodup.mpr C.isCycle.isTrail.edges_nodup) e h]
        simp [h, Nat.add_comm]
      · simp [h]
  constructor
  · intro G; apply Multiset.ext.mpr; intro e
    by_cases B : e ∈ (Ὗ (ᾋ n)).edgeFinset
    · rw [A, G e B]; exact (Ὦ.mp (Ὗ (ᾋ n)).edgeFinset.nodup e B).symm
    · have j (c : ὠ (Ὗ (ᾋ n))) : e ∉ c.edges := λ h => B (mem_edgeFinset.mpr (c.walk.edges_subset_edgeSet h))
      rw [count_eq_zero_of_notMem (show e ∉ é (ᾋ n) from B), A]; simp [j]
  · intro eq e B; rw [← A, eq]; exact Ὦ.mp (Ὗ (ᾋ n)).edgeFinset.nodup e B
def Û {V : Type*} [὜ V] (u v w z : V) : Ὑ V → Ὑ V :=
  Sym2.lift ⟨λ a b =>
    if a = w ∨ a = z ∨ b = w ∨ b = z then s(Equiv.swap u v a, Equiv.swap u v b) else s(a,b),
    λ a b => by
      dsimp only
      by_cases h : a = w ∨ a = z ∨ b = w ∨ b = z
      · rw [if_pos h, if_pos (by tauto), Ὣ]
      · rw [if_neg h, if_neg (by tauto), Ὣ]⟩
lemma ä {V W : Type*} (f : V → W) (a b : V) (j : ὘ V) :
    (À a j b).map (Sym2.map f) = À (f a) (j.map f) (f b) := by
  induction j generalizing a with
  | nil => simp [À]
  | cons x j k => simp [À, k]
lemma ī {V W : Type*} [὜ V] [὜ W] (f : V ↪ W)
    (u v w z : V) (E : ὖ (Ὑ V)) :
    (E.map (Sym2.map f)).map (Û (f u) (f v) (f w) (f z)) =
      (E.map (Û u v w z)).map (Sym2.map f) := by
  have A (x : V) : (Equiv.swap (f u) (f v)) (f x) = f (Equiv.swap u v x) := by
    by_cases C : x = u <;> by_cases B : x = v <;> simp [Equiv.swap_apply_def, C, B, f.injective.eq_iff]
  simp only [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro e _
  induction e using Ὤ with
  | h a b =>
    simp only [Function.comp_apply, Sym2.map_mk, Û, Sym2.lift_mk,
      f.injective.eq_iff]
    split <;> simp [A]
abbrev ð : ὖ (Ὑ (ᾋ 8)) :=
  À 0 [1,2,3] 0 + À 0 [4,5,6] 7
lemma Τ : ∀ t : ᾋ 8,
    t ≠ 2 ∧ t ≠ 6 ∧ ð.count s(2,t) + ð.count s(6,t) = 1 ↔
      t = 1 ∨ t = 3 ∨ t = 5 ∨ t = 7 := by decide
lemma Œ :
    ð.map (Û 2 6 1 3) = À 0 [1,6,5,4] 0 + À 0 [3,6] 7 := by decide
lemma š :
    ð.map (Û 2 6 1 5) = À 0 [3,2,5,4] 0 + À 0 [1,6] 7 := by decide
lemma œ :
    ð.map (Û 2 6 1 7) = À 0 [1,6,5,4] 0 + À 0 [3,2] 7 := by decide
section
variable {V W : Type*} [὜ V] [὜ W]
lemma Ď (f : V ↪ W) (u v x : V) (E : ὖ (Ὑ V)) :
    Ã (f u) (f v) (f x) (E.map (Sym2.map f)) = Ã u v x E := by
  have k : Å (f u) (f v) (f x) ↔ Å u v x := by
    simp [Å]
  unfold Ã
  simp only [k]
  split <;> try rfl
  exact congrArg₂ (· + ·)
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(u,x))
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(v,x))
omit [὜ V] in
lemma ą (f : V ↪ W) (u v : V) (x : W) (j : x ∉ Set.range f)
    (E : ὖ (Ὑ V)) :
    Ã (f u) (f v) x (E.map (Sym2.map f)) = 0 := by
  have d (a : V) : s(f a,x) ∉ E.map (Sym2.map f) := by
    rintro h
    obtain ⟨e, _, A⟩ := Multiset.mem_map.mp h
    have w : x ∈ e.map f := A ▸ Sym2.mem_mk_right ..
    obtain ⟨b, _, e⟩ := Sym2.mem_map.mp w
    exact j ⟨b,e⟩
  simp [Ã, count_eq_zero_of_notMem (d u), count_eq_zero_of_notMem (d v)]
lemma χ {u v w z : V} (hw : Å u v w) (hz : Å u v z) :
    ß u v {w,z} = Û u v w z := by
  funext e
  induction e using Ὤ with
  | h a b =>
    simp only [ß, Sym2.mem_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Û, Sym2.lift_mk, Sym2.map_mk]
    split <;> split <;> first | rfl | grind
lemma ÿ {u v a b : V} (k : ὘ V) (A : Å u v a)
    (D : Å u v b) (C : ∀ t ∈ k, Å u v t) :
    (∀ x, Ã u v x (À a k b) = 0) ∧
      ∀ S : Set V, (À a k b).map (ß u v S) = À a k b := by
  have q (i j : V) (H : Å u v i) (G : Å u v j) (x : V) :
      Ã u v x {s(i,j)} = 0 := by
    simp [Ã, Å, count_singleton]
    unfold Å at H G
    grind
  induction k generalizing a with
  | nil =>
    exact ⟨q _ _ A D, λ S => by simp [À, (ü u v S).ὃ a b (Or.inl ⟨A,D⟩)]⟩
  | cons c cs E =>
    have B := C c (by simp)
    obtain ⟨h₁, h₂⟩ := E B (λ t F => C t (ὶ _ F))
    refine ⟨λ x => ?_, λ S => ?_⟩
    · rw [À, ← ᾅ, è, q _ _ A B, h₁, zero_add]
    · rw [À, map_cons, (ü u v S).ὃ _ _ (Or.inl ⟨A,B⟩), h₂]
lemma ď [Ὕ W] (f : V ↪ W) (u v w : V) (C : u ≠ v)
    (E : ὖ (Ὑ V)) (H : Ã u v w E = 1) (D : ὖ (Ὑ W))
    (clear : ∀ t, Ã (f u) (f v) t D = 0)
    (ὃ : ∀ S, D.map (ß (f u) (f v) S) = D)
    (P : Ë W) (full : Â P + (E.map (Sym2.map f) + D) ∈ Æ W) :
    ∃ z, z ≠ w ∧ Ã u v z E = 1 ∧ ∃ B : Ë W,
      B.map ὡ = P.map ὡ ∧
      Â B + ((E.map (Û u v w z)).map (Sym2.map f) + D) ∈ Æ W := by
  have h (t : V) : Ã (f u) (f v) (f t) (E.map (Sym2.map f) + D) = Ã u v t E := by
    rw [è, clear, Ď, Nat.add_zero]
  obtain ⟨x, A, G, B, K, L⟩ := ϔ (λ e => C (f.injective e)) P _ full (f w)
    ((h w).trans H)
  have k : x ∈ Set.range f := by
    by_contra off
    rw [è, clear, ą f u v x off E] at G
    omega
  obtain ⟨z, rfl⟩ := k
  have F := (h z).symm.trans G
  have q (t : V) (J : Ã u v t E = 1) : Å (f u) (f v) (f t) := by
    have base : Å u v t := by
      by_contra bad
      simp [Ã, bad] at J
    exact ⟨λ e => base.1 (f.injective e), λ e => base.2 (f.injective e)⟩
  refine ⟨z, λ e => A (ὥ f e), F, B, K, ?_⟩
  rwa [Multiset.map_add, ὃ, χ (q w H) (q z F), ī] at L
end
lemma Ϛ {n : ℕ} (f : ᾋ 8 ↪ ᾋ n) (T : ὘ (ᾋ n))
    (Z : T.Nodup) (k : ∀ i, f i ∉ T) (P : Ë (ᾋ n))
    (full : Â P + (ð.map (Sym2.map f) + À (f 7) T (f 0)) ∈ Æ (ᾋ n)) :
    ∃ C : Ë (ᾋ n), Â C ∈ Æ (ᾋ n) ∧
      C.map ὡ = 5 ::ₘ (T.length + 4) ::ₘ P.map ὡ := by
  have H (i : ᾋ 8) (h₁ : i ≠ 2) (h₂ : i ≠ 6) : Å (f 2) (f 6) (f i) :=
    ⟨λ e => h₁ (f.injective e), λ e => h₂ (f.injective e)⟩
  have Y (t : ᾋ n) (h : t ∈ T) : Å (f 2) (f 6) t :=
    ⟨λ e => k 2 (e ▸ h), λ e => k 6 (e ▸ h)⟩
  obtain ⟨clear,ὃ⟩ := ÿ T (H 7 (by decide) (by decide))
    (H 0 (by decide) (by decide)) Y
  obtain ⟨z, hz, J, Q, ᾎ, M⟩ := ď f 2 6 1 (by decide) ð
    (by decide) _ clear ὃ P full
  have G : Å 2 6 z := by
    by_contra h
    simp [Ã, h] at J
  have D := (Τ z).mp ⟨G.1, G.2, by simpa [Ã,G] using J⟩
  have ὇ (A B : ὘ (ᾋ 8)) (ᾍ : (0 :: A).Nodup) (ᾌ : (0 :: (B ++ [7])).Nodup)
      (W : A.length = 4) (V : B.length = 2)
      (eq : ð.map (Û 2 6 1 z) = À 0 A 0 + À 0 B 7) :
      ∃ C : Ë (ᾋ n), Â C ∈ Æ (ᾋ n) ∧
      C.map ὡ = 5 ::ₘ (T.length + 4) ::ₘ P.map ὡ := by
    obtain ⟨C, ᾑ, ᾒ⟩ := ã (f 0) (A.map f)
      ((ὲ f.injective).mpr ᾍ) (by simp [W])
    have K : ((0 :: (B ++ [7])).map f ++ T).Nodup := by
      rw [ά]
      exact ⟨(ὲ f.injective).mpr ᾌ, Z,
        λ t ᾏ _ ᾐ R => by obtain ⟨i, _, rfl⟩ := ᾀ.mp ᾏ; exact k i (R ▸ ᾐ)⟩
    obtain ⟨X, L, U⟩ := ã (f 0) (B.map f ++ f 7 :: T)
      (by simpa using K) (by simp [V])
    refine ⟨C ::ₘ X ::ₘ Q, ?_, ?_⟩
    · rw [eq, ᾄ, ä, ä] at M
      simp only [Â, cons_bind] at M ⊢
      rw [ᾒ, U, á]
      convert M using 1
      abel
    · have h₁ : C.length = 5 := by simpa [W] using ᾑ
      have h₂ : X.length = T.length + 4 := by simp [V] at L; omega
      simp [h₁,h₂,ᾎ]
  rcases D with e | rfl | rfl | rfl
  · contradiction
  · exact ὇ [1,6,5,4] [3,6] (by decide) (by decide) rfl rfl Œ
  · exact ὇ [3,2,5,4] [1,6] (by decide) (by decide) rfl rfl š
  · exact ὇ [1,6,5,4] [3,2] (by decide) (by decide) rfl rfl œ
lemma θ {n : ℕ} (hn : 15 ≤ n) (P : Ë (ᾋ n))
    (C D : ὠ (Ὗ (ᾋ n))) (u : ᾋ n)
    (all : Â (C ::ₘ D ::ₘ P) ∈ Æ (ᾋ n))
    (hC : C.length = 4) (hD : D.length + 3 = n)
    (ᾍ : u ∈ C.walk.support) (ᾌ : u ∈ D.walk.support)
    (only : ∀ t, t ∈ C.walk.support → t ∈ D.walk.support → t = u) :
    ∃ Q : Ë (ᾋ n), Â Q ∈ Æ (ᾋ n) ∧
      Q.map ὡ = 5 ::ₘ (D.length - 1) ::ₘ P.map ὡ := by
  obtain ⟨A, S, _, lA, ᾐ, W⟩ := í C u ᾍ
  obtain ⟨B, M, _, Z, ᾏ, V⟩ := í D u ᾌ
  have R : ∀ t ∈ u :: A, t ∉ B := by
    intro t U h
    have e := only t ((W t).mp U) ((V t).mp (ὶ _ h))
    exact (὾.mp M).1 (e ▸ h)
  have H : ((u :: A) ++ B).Nodup := by
    rw [ά]
    exact ⟨S, (὾.mp M).2, λ _ U _ h e => R _ U (e ▸ h)⟩
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, A = [a,b,c] :=
    ⟨_, _, _, List.eq_getElem_of_length_eq_three A (by omega)⟩
  obtain ⟨d,e,k,g,T,rfl⟩ : ∃ d e k g T, B = d :: e :: k :: g :: T := by
    have G : 4 ≤ B.length := by omega
    cases B with
    | nil => simp at G
    | cons d B =>
      cases B with
      | nil => simp at G
      | cons e B =>
        cases B with
        | nil => simp at G
        | cons k B =>
          cases B with
          | nil => simp at G
          | cons g T => exact ⟨d,e,k,g,T,rfl⟩
  let z := [u,a,b,c,d,e,k,g]
  change (z ++ T).Nodup at H
  have J := ά.mp H
  let f : ᾋ 8 ↪ ᾋ n := ⟨z.get, List.nodup_iff_injective_get.mp J.1⟩
  have K (i : ᾋ 8) : f i ∉ T := λ h =>
    J.2.2 _ (List.get_mem z i) _ h rfl
  simp only [Â, cons_bind] at all
  change (C.edges : ὖ _) + ((D.edges : ὖ _) + Â P) ∈ Æ _ at all
  rw [ᾐ,ᾏ, show À u (d :: e :: k :: g :: T) u =
    À u [d,e,k] g + À g T u from á u g u [d,e,k] T] at all
  obtain ⟨Q,ᾎ,Y⟩ := Ϛ f T J.2.1 K P (by
    unfold ð
    rw [ᾄ, ä, ä]
    change Â P + ((À u [a,b,c] u + À u [d,e,k] g) + À g T u) ∈ Æ _
    convert all using 1
    abel)
  have X : D.length - 1 = T.length + 4 := by simp at Z; omega
  exact ⟨Q, ᾎ, by simpa only [X] using Y⟩
lemma ú {n : ℕ} (C : Ì n) (t : ᾋ n) :
    t ∈ Á C ↔ t ∈ C.walk.support := by
  simp only [Á, ὿]
  constructor
  · exact έ
  · intro h
    rw [← C.walk.cons_tail_support, ᾁ] at h
    rcases h with rfl | h
    · rw [← C.walk.support_tail_of_not_nil C.isCycle.not_nil]
      exact C.walk.tail.end_mem_support
    · exact h
lemma ΢ {n : ℕ} (z : 15 ≤ n) (P : Ë (ᾋ n)) (C D : Ì n)
    (j : Ö (C ::ₘ D ::ₘ P)) (J : C.length = 4) (H : D.length + 3 = n)
    (inter : (Á C ∩ Á D).card = 1) :
    Ô n (5 ::ₘ (D.length - 1) ::ₘ lengths P) := by
  obtain ⟨u, k⟩ := Finset.card_eq_one.mp inter
  have only (x : ᾋ n) : (x ∈ Á C ∧ x ∈ Á D) ↔ x = u := by
    rw [← Finset.mem_inter, k, Finset.mem_singleton]
  obtain ⟨E, B⟩ := (only u).mpr rfl
  obtain ⟨Q, G, A⟩ := θ z P C D u ((Í _).mp j)
    J H ((ú C u).mp E) ((ú D u).mp B)
    (λ t h₁ h₂ => (only t).mp ⟨(ú C t).mpr h₁, (ú D t).mpr h₂⟩)
  exact ⟨Q, (Í _).mpr G, A⟩
lemma ſ {n k : ℕ} (A : ὘ (ᾋ n)) (nodup : A.Nodup)
    (S : ὗ (ᾋ n)) (sub : A.toFinset ⊆ S) (ὁ : S.card ≤ k) (Q : k ≤ n) :
    ∃ f : ᾋ k ↪ ᾋ n, (∀ (i : ℕ) (H : i < A.length),
      ∃ h : i < k, f ⟨i,h⟩ = A[i]) ∧ ∀ x ∈ S, x ∈ Set.range f := by
  obtain ⟨U, G, _, M⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) ὁ
    (by simpa using Q)
  let C := U \ A.toFinset
  let z := A ++ C.toList
  have B : A.toFinset ⊆ U := sub.trans G
  have P : z.Nodup := by
    rw [ά]
    refine ⟨nodup, C.nodup_toList, ?_⟩
    intro x J y R e
    subst y
    exact (Finset.mem_sdiff.mp ((Finset.mem_toList).mp R)).2 (὿.mpr J)
  have D : z.length = k := by
    simp only [z, List.length_append, Finset.length_toList, C,
      Finset.card_sdiff_of_subset B, ὴ nodup, M]
    have K := Finset.card_le_card B
    rw [ὴ nodup, M] at K
    omega
  let f : ᾋ k ↪ ᾋ n :=
    ⟨λ i => z.get (i.cast D.symm), λ i j h => Fin.ext (ὥ (λ t : ᾋ z.length => t.val) (P.injective_get h))⟩
  refine ⟨f, ?_, ?_⟩
  · intro i H
    have hi' : i < k := by rw [← D]; exact Nat.lt_of_lt_of_le H (by simp [z])
    exact ⟨hi', by simp [f,z, List.getElem_append_left H]⟩
  · intro x J
    have mem : x ∈ z := by
      by_cases h : x ∈ A
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (Finset.mem_toList.mpr
          (Finset.mem_sdiff.mpr ⟨G J, by simpa using h⟩))
    obtain ⟨i,H,e⟩ := List.getElem_of_mem mem
    exact ⟨⟨i, by omega⟩, e⟩
structure Ù (V : Type*) where
  first : V
  Ἶ : ὘ V
deriving DecidableEq
def Ù.edges {V : Type*} (p : Ù V) := À p.first p.Ἶ p.first
def Ù.Ἷ {V : Type*} [὜ V] (p : Ù V) : Ὓ :=
  decide ((p.first :: p.Ἶ).Nodup ∧ 2 ≤ p.Ἶ.length)
def Ø {V : Type*} (b : ὘ (Ù V)) : ὖ (Ὑ V) := (b.map Ù.edges).sum
def Ć {V : Type*} (b : ὘ (Ù V)) : ὖ ℕ :=
  (b.map (λ p => p.Ἶ.length + 1) : ὘ ℕ)
lemma υ {k n : ℕ} (f : ᾋ k ↪ ᾋ n) (A : ὘ (Ù (ᾋ k)))
    (G : A.all Ù.Ἷ = true) :
    ∃ C : Ë (ᾋ n), C.map ὡ = Ć A ∧
      Â C = (Ø A).map (Sym2.map f) := by
  induction A with
  | nil => exact ⟨0, rfl, by simp [Â, Ø]⟩
  | cons p A J =>
    obtain ⟨L, K⟩ := Bool.and_eq_true_iff.mp G
    obtain ⟨H,E⟩ := of_decide_eq_true L
    obtain ⟨C, P, D⟩ := J K
    obtain ⟨c, M, N⟩ := ã (f p.first) (p.Ἶ.map f)
      ((ὲ f.injective).mpr H) (by simpa using E)
    refine ⟨c ::ₘ C, ?_, ?_⟩
    · simp [Ć, P, M]
    · simp only [Â, cons_bind] at D ⊢
      rw [D, N]
      simp [Ø, Ù.edges, ä]
inductive Ñ (k : ℕ)
  | ὇ (ps : ὘ (Ù (ᾋ k)))
  | Ὀ (u v w : ᾋ k) (next : ᾋ k → Ñ k)
def Ñ.ὀ {k : ℕ} (M : ὖ ℕ) (E : ὖ (Ὑ (ᾋ k))) :
    Ñ k → Ὓ
  | .὇ ps => ps.all Ù.Ἷ && decide (Ć ps = M ∧ Ø ps = E)
  | .Ὀ u v w next =>
    decide (u ≠ v ∧ Ã u v w E = 1) &&
      decide (∀ z : ᾋ k, z ≠ w → Ã u v z E = 1 →
        (next z).ὀ M (E.map (Û u v w z)) = true)
lemma Ñ.sound {k n : ℕ} (f : ᾋ k ↪ ᾋ n) (M : ὖ ℕ)
    (E : ὖ (Ὑ (ᾋ k))) (s : Ñ k) (q : s.ὀ M E = true)
    (P : Ë (ᾋ n)) (full : Â P + E.map (Sym2.map f) ∈ Æ (ᾋ n)) :
    ∃ C : Ë (ᾋ n), Â C ∈ Æ (ᾋ n) ∧
      C.map ὡ = M + P.map ὡ := by
  induction s generalizing P E with
  | ὇ ps =>
    simp only [ὀ, ᾆ, ᾊ] at q
    obtain ⟨C, G, J⟩ := υ f ps q.1
    refine ⟨C + P, ?_, ?_⟩
    · rw [show Â (C + P) = Â C + Â P by simp [Â], J, q.2.2, add_comm]
      exact full
    · simp only [ᾄ]
      rw [G, q.2.1]
  | Ὀ u v w next ih =>
    simp only [ὀ, ᾆ, ᾊ] at q
    obtain ⟨z, A, D, Q, B, H⟩ := ď f u v w q.1.1 E q.1.2 0
      (by simp [Ã]) (by simp) P (by simpa using full)
    have j := q.2 z A D
    simpa [B] using ih z _ j Q (by simpa using H)
def Ï {V : Type*} (a b c : V) := À a [b,c] a
def Ð (a b c : ᾋ 8) :=
  Ï 0 1 2 + Ï 0 3 4 + Ï a b c
lemma Ļ {n : ℕ} (C : ὠ (Ὗ (ᾋ n))) (u : ᾋ n)
    (v : u ∈ C.walk.support) (hc : C.length = 3) :
    ∃ a b, [u,a,b].Nodup ∧ (C.edges : ὖ (Ὑ (ᾋ n))) = Ï u a b := by
  obtain ⟨L, j, _, hs, e, _⟩ := í C u v
  obtain ⟨a,b,rfl⟩ : ∃ a b, L = [a,b] := ⟨_,_, List.eq_getElem_of_length_eq_two L (by omega)⟩
  exact ⟨a,b,j,e⟩
lemma ς (i j k : Fin 8) (A : [i,j,k].Nodup) :
    ∃ a b c, a < b ∧ b < c ∧ Ï i j k = Ï a b c := by
  have w (x y z : Fin 8) : Ï x y z = Ï x z y := by
    simpa [Ï] using (ģ x x [y,z]).symm
  have q (x y z : Fin 8) : Ï x y z = Ï y z x := by
    simp only [Ï, À, ← ᾅ]
    abel
  simp at A
  by_cases hij : i < j <;> by_cases hjk : j < k <;> by_cases hik : i < k
  all_goals first
    | exact ⟨i,j,k,by omega,by omega,rfl⟩
    | exact ⟨i,k,j,by omega,by omega,w ..⟩
    | exact ⟨j,k,i,by omega,by omega,q ..⟩
    | exact ⟨j,i,k,by omega,by omega,(q i j k).trans (w ..)⟩
    | exact ⟨k,i,j,by omega,by omega,(q k i j).symm⟩
    | exact ⟨k,j,i,by omega,by omega,(q k i j).symm.trans (w ..)⟩
lemma Ž {n : ℕ} (hn : 15 ≤ n) (P : Ë (ᾋ n))
    (A B C : ὠ (Ὗ (ᾋ n))) (u : ᾋ n)
    (ᾌ : Â (A ::ₘ B ::ₘ C ::ₘ P) ∈ Æ (ᾋ n))
    (ᾛ : A.length = 3) (ᾚ : B.length = 3) (ᾙ : C.length = 3)
    (ᾗ : u ∈ A.walk.support) (ᾖ : u ∈ B.walk.support)
    (U : ∀ a b c : ᾋ 8, a < b → b < c → (Ð a b c).Nodup → ∃ s : Ñ 8,
      s.ὀ (4 ::ₘ 5 ::ₘ 0) (Ð a b c) = true) :
    ∃ Q : Ë (ᾋ n), Â Q ∈ Æ (ᾋ n) ∧
      Q.map ὡ = 4 ::ₘ 5 ::ₘ P.map ὡ := by
  obtain ⟨a,b,ndA,ᾞ⟩ := Ļ A u ᾗ ᾛ
  obtain ⟨c,d,ndB,ᾝ⟩ := Ļ B u ᾖ ᾚ
  let x := C.base
  obtain ⟨y,z,Y,ᾜ⟩ := Ļ C x C.walk.start_mem_support ᾙ
  let H := Ï u a b + Ï u c d + Ï x y z
  have K : Â P + H ∈ Æ (ᾋ n) := by
    have h := ᾌ
    simp only [Â, cons_bind] at h
    rw [ᾞ,ᾝ,ᾜ] at h
    unfold H Â
    convert h using 1
    abel
  have J : H.Nodup := by
    apply Ὧ.mpr
    intro e
    have h := Ὧ.mp (Ὗ (ᾋ n)).edgeFinset.nodup e
    change (é (ᾋ n)).count e ≤ 1 at h
    have Z := le_iff_count.mp (Ġ K) e
    rw [count_add] at Z
    omega
  let G := [u,a,b,c,d]
  have X : G.Nodup := by
    have different (i j : ᾋ n) (W : i = a ∨ i = b) (V : j = c ∨ j = d) : i ≠ j := by
      intro eq
      subst j
      have h := Ὧ.mp J s(u,i)
      have h₁ : s(u,i) ∈ Ï u a b := by
        rcases W with rfl | rfl <;> simp [Ï,À,Ὣ]
      have h₂ : s(u,i) ∈ Ï u c d := by
        rcases V with rfl | rfl <;> simp [Ï,À,Ὣ]
      have := count_pos.mpr h₁
      have := count_pos.mpr h₂
      simp only [H,count_add] at h
      omega
    simp [G] at *
    grind
  let E := (G ++ [x,y,z]).toFinset
  obtain ⟨f, T, R⟩ := ſ G X E
    (by intro t ᾔ; simp [E, ὿.mp ᾔ])
    (show E.card ≤ 8 from (List.toFinset_card_le _).trans (by rfl))
    (show 8 ≤ n by omega)
  have D (i : ᾋ 5) : f ⟨i,by omega⟩ = G[i] := (T i i.isLt).choose_spec
  obtain ⟨i, W⟩ := R x (by simp [E])
  obtain ⟨j, V⟩ := R y (by simp [E])
  obtain ⟨k, ᾐ⟩ := R z (by simp [E])
  obtain ⟨ᾏ,ᾎ,ᾍ,ᾓ,ᾒ,eq⟩ := ς i j k ((ὲ f.injective).mp (by simpa [W,V,ᾐ] using Y))
  have M : (Ð ᾏ ᾎ ᾍ).map (Sym2.map f) = H := by
    unfold Ð H
    rw [← eq]
    simp only [Ï, ᾄ, ä, ᾉ, List.map_nil]
    change À (f 0) [f 1,f 2] (f 0) + À (f 0) [f 3,f 4] (f 0) + À (f i) [f j,f k] (f i) = _
    rw [show f 0 = u from D 0, show f 1 = a from D 1, show f 2 = b from D 2,
      show f 3 = c from D 3, show f 4 = d from D 4, W, V, ᾐ]
  have Ἷ := (nodup_map_iff_of_injective (Sym2.map.injective f.injective)).mp (M ▸ J)
  obtain ⟨s,ᾕ⟩ := U ᾏ ᾎ ᾍ ᾓ ᾒ Ἷ
  obtain ⟨Q,ᾘ,ᾑ⟩ := Ñ.sound f _ _ s ᾕ P (M ▸ K)
  exact ⟨Q, ᾘ, by simpa using ᾑ⟩
def Ŋ (a b c d e f g : ᾋ 8) : Ñ 8 := .὇ [⟨0,[a,b,c]⟩,⟨0,[d,e,f,g]⟩]
def π (u v w : ᾋ 8) (l : ὘ (ᾋ 8 × Ñ 8)) : Ñ 8 :=
  .Ὀ u v w λ z => (l.lookup z).getD (.὇ [])
def ἄ : Ñ 8 := π 0 1 3 [
  (4, π 3 5 0 [(1, Ŋ 1 4 3 2 1 5 6), (4, Ŋ 2 1 3 1 4 5 6), (6, Ŋ 1 3 6 2 1 4 3)]),
  (5, Ŋ 1 3 4 2 1 5 6), (6, Ŋ 1 3 4 2 1 6 5)]
def ἃ : Ñ 8 := Ŋ 1 3 4 2 1 5 3
def ἂ : Ñ 8 := π 3 5 0 [(1, Ŋ 1 3 4 2 1 6 5), (4, Ŋ 1 5 4 2 1 6 5), (6, Ŋ 2 1 5 1 6 3 4)]
def ἁ : Ñ 8 := π 1 5 0 [
  (2, π 3 6 0 [(4, Ŋ 2 5 6 4 6 7 5), (5, Ŋ 4 3 5 2 5 7 6), (7, Ŋ 2 5 6 4 3 7 5)]),
  (6, π 3 6 0 [(1, Ŋ 5 7 6 2 1 3 4), (4, Ŋ 2 1 6 4 6 7 5), (7, Ŋ 2 1 6 4 3 7 5)]),
  (7, π 3 7 0 [(1, Ŋ 5 6 7 2 1 3 4), (4, Ŋ 2 1 7 4 7 6 5), (6, Ŋ 2 1 7 4 3 6 5)])]
lemma ἕ : ἄ.ὀ (4 ::ₘ 5 ::ₘ 0) (Ð 0 5 6) = true := by decide
lemma ἔ : ἃ.ὀ (4 ::ₘ 5 ::ₘ 0) (Ð 1 3 5) = true := by decide
lemma ἓ : ἂ.ὀ (4 ::ₘ 5 ::ₘ 0) (Ð 1 5 6) = true := by decide
lemma ἒ : ἁ.ὀ (4 ::ₘ 5 ::ₘ 0) (Ð 5 6 7) = true := by decide
def ϡ (a b c : ᾋ 8) : ᾋ 8 → ᾋ 8 :=
  let (x1, x2, x3, x4) : ᾋ 8 × ᾋ 8 × ᾋ 8 × ᾋ 8 :=
    if a = 2 then (2, 1, 3, 4) else if a = 3 then (3, 4, 1, 2) else if a = 4 then (4, 3, 1, 2) else (1, 2, 3, 4)
  let (y3, y4) := if b = 4 then (x4, x3) else (x3, x4)
  let (z5, z6, z7) : ᾋ 8 × ᾋ 8 × ᾋ 8 :=
    if b = 5 ∧ c = 7 then (5, 7, 6) else if b = 6 ∧ c = 7 then (6, 7, 5)
    else if c = 6 then (6, 5, 7) else if c = 7 ∧ b < 5 then (7, 5, 6) else (5, 6, 7)
  λ i => match i.val with
    | 0 => 0 | 1 => x1 | 2 => x2 | 3 => y3 | 4 => y4 | 5 => z5 | 6 => z6 | _ => z7
lemma ἑ : ∀ a b c : ᾋ 8, a < b → b < c → (Ð a b c).Nodup →
    Function.Injective (ϡ a b c) ∧
    (Ð a b c = (Ð 0 5 6).map (Sym2.map (ϡ a b c)) ∨
     Ð a b c = (Ð 1 3 5).map (Sym2.map (ϡ a b c)) ∨
     Ð a b c = (Ð 1 5 6).map (Sym2.map (ϡ a b c)) ∨
     Ð a b c = (Ð 5 6 7).map (Sym2.map (ϡ a b c))) := by
  intro a; fin_cases a <;> decide
def Ù.἟ {V : Type*} (w : Ù V) := w.first :: w.Ἶ
def Ù.map {V W : Type*} (f : V → W) (p : Ù V) : Ù W := ⟨f p.first, p.Ἶ.map f⟩
@[simp] theorem Ù.vertices_map {V W : Type*} (f : V → W) (p : Ù V) :
    (p.map f).἟ = p.἟.map f := rfl
lemma Ù.edges_map {V W : Type*} (f : V → W) (p : Ù V) :
    (p.map f).edges = p.edges.map (Sym2.map f) := (ä f p.first p.first p.Ἶ).symm
lemma Ħ {V W : Type*} (f : V → W) (j : ὘ (Ù V)) :
    Ø (j.map (Ù.map f)) = (Ø j).map (Sym2.map f) := by
  induction j with
  | nil => simp [Ø]
  | cons p j k =>
    simp only [Ø,ᾉ,List.sum_cons,ᾄ] at k ⊢
    rw [Ù.edges_map,k]
lemma Ϙ {k n : ℕ} (K : k ≤ n) (B : ὘ (Ù (ᾋ n)))
    (A : (B.flatMap Ù.἟).length ≤ k) :
    ∃ (f : ᾋ k ↪ ᾋ n) (G : ὘ (Ù (ᾋ k))), B = G.map (Ù.map f) := by
  let S := (B.flatMap Ù.἟).toFinset
  obtain ⟨f, _, C⟩ := ſ [] List.nodup_nil S (by simp)
    ((List.toFinset_card_le _).trans A) K
  by_cases h : 0 < k
  · let : Nonempty (ᾋ k) := ⟨⟨0,h⟩⟩
    let g := Function.invFun f
    have left (x : ᾋ n) (H : x ∈ S) : f (g x) = x :=
      Function.invFun_eq (C x H)
    refine ⟨f, B.map (.map g), ?_⟩
    rw [ᾈ]
    conv_lhs => rw [← List.map_id B]
    apply List.map_congr_left
    intro p J
    obtain ⟨a, E⟩ := p
    have j (t : ᾋ n) (D : t ∈ a :: E) : t ∈ S :=
      ὿.mpr (ᾂ.mpr ⟨_, J, D⟩)
    dsimp [Ù.map]
    congr 1
    · exact (left a (j a (by simp))).symm
    · rw [ᾈ]
      conv_lhs => rw [← List.map_id E]
      exact List.map_congr_left λ t D => (left t (j t (ὶ _ D))).symm
  · cases B with
    | nil => exact ⟨f, [], rfl⟩
    | cons p B => simp [Ù.἟] at A; omega
lemma ε {k n : ℕ} (f : ᾋ k ↪ ᾋ n) (j : ὘ (Ù (ᾋ k)))
    (P : Ë (ᾋ n)) (full : Â P + Ø (j.map (.map f)) ∈ Æ (ᾋ n))
    (m : ὖ ℕ) (g : ∃ s : Ñ k, s.ὀ m (Ø j) = true) :
    ∃ Q : Ë (ᾋ n), Â Q ∈ Æ (ᾋ n) ∧
      Q.map ὡ = m + P.map ὡ := by
  obtain ⟨s, v⟩ := g
  exact s.sound f m _ v P ((Ħ f j) ▸ full)
lemma î {n : ℕ} (C : ὠ (Ὗ (ᾋ n))) :
    ∃ p : Ù (ᾋ n), p.Ἷ = true ∧ p.Ἶ.length + 1 = C.length ∧
      (C.edges : ὖ (Ὑ (ᾋ n))) = p.edges ∧
      ∀ x, x ∈ p.἟ ↔ x ∈ C.walk.support := by
  obtain ⟨v, A, f, j, B, mem⟩ := í C C.base C.walk.start_mem_support
  exact ⟨⟨C.base,v⟩, decide_eq_true ⟨A,f⟩, j.symm, B, mem⟩
def ľ {V : Type*} [὜ V] (b : ὘ (Ù V)) (v : V) : ὘ Ὓ :=
  b.map λ p => decide (v ∈ p.἟)
def Η {k : ℕ} (q : ὘ ℕ) (b : ὘ (὘ Ὓ)) (m : ὖ ℕ) : Prop :=
  ∀ (j : ὘ (Ù (ᾋ k))) (v : ᾋ k), (j.map λ p => p.Ἶ.length + 1) = q →
    j.all Ù.Ἷ = true → ľ j v ∈ b → (Ø j).Nodup →
    ∃ s : Ñ k, s.ὀ m (Ø j) = true
lemma Ū {n k : ℕ} (V : k ≤ n) {E : ὘ ℕ} {A : ὘ (὘ Ὓ)}
    {m : ὖ ℕ} (C : Η (k := k) E A m)
    (P : Ë (ᾋ n)) (D : ὘ (Ù (ᾋ n))) (v : ᾋ n)
    (full : Â P + Ø D ∈ Æ (ᾋ n)) (U : D.all Ù.Ἷ = true)
    (K : (D.map λ p => p.Ἶ.length + 1) = E) (J : ľ D v ∈ A)
    (B : v ∈ D.flatMap Ù.἟) (G : (D.flatMap Ù.἟).length ≤ k) :
    ∃ Q : Ë (ᾋ n), Â Q ∈ Æ (ᾋ n) ∧
      Q.map ὡ = m + P.map ὡ := by
  obtain ⟨f,T,rfl⟩ := Ϙ V D G
  obtain ⟨p,X,W⟩ := ᾂ.mp B
  obtain ⟨q,hq,rfl⟩ := ᾀ.mp X
  obtain ⟨z,_,rfl⟩ := ᾀ.mp (show v ∈ q.἟.map f from W)
  apply ε f T P full m
  apply C T z
  · simpa [List.map_map, Ù.map, Function.comp_def] using K
  · apply ᾃ.mpr
    intro p h
    have := ᾃ.mp U (p.map f) (List.mem_map_of_mem h)
    exact decide_eq_true (show p.἟.Nodup ∧ 2 ≤ p.Ἶ.length from
      ⟨(ὲ f.injective).mp (of_decide_eq_true this).1,
        by simpa [Ù.map] using (of_decide_eq_true this).2⟩)
  · simpa [ľ, List.map_map, Function.comp_def] using J
  · rw [Ħ] at full
    apply (nodup_map_iff_of_injective (Sym2.map.injective f.injective)).mp
    apply Ὧ.mpr
    intro e
    have h := Ὧ.mp (Ὗ (ᾋ n)).edgeFinset.nodup e
    change (é (ᾋ n)).count e ≤ 1 at h
    have R := le_iff_count.mp (Ġ full) e
    rw [count_add] at R
    omega
abbrev Ĝ := Η (k := 15) [4,3,3]
  [[true,true,false],[false,true,true],[true,true,true]] (5 ::ₘ 5 ::ₘ 0)
abbrev Ċ := Η (k := 15) [4,4,4,3]
  [[true,true,true,false],[true,true,true,true]] (5 ::ₘ 5 ::ₘ 5 ::ₘ 0)
lemma ş {n : ℕ} (X : 15 ≤ n) (q : Ĝ)
    (P : Ë (ᾋ n)) (A B C : ὠ (Ὗ (ᾋ n))) (v : ᾋ n)
    (full : Â (A ::ₘ B ::ₘ C ::ₘ P) ∈ Æ (ᾋ n))
    (hA : A.length = 4) (hB : B.length = 3) (hC : C.length = 3)
    (W : v ∈ B.walk.support) (x : v ∈ A.walk.support ∨ v ∈ C.walk.support) :
    ∃ Q : Ë (ᾋ n), Â Q ∈ Æ (ᾋ n) ∧
      Q.map ὡ = 5 ::ₘ 5 ::ₘ P.map ὡ := by
  obtain ⟨a, M, lena, S, H⟩ := î A
  have V : a.Ἶ.length = 3 := by omega
  obtain ⟨b, K, lenb, R, G⟩ := î B
  have U : b.Ἶ.length = 2 := by omega
  obtain ⟨c, J, lenc, N, E⟩ := î C
  have T : c.Ἶ.length = 2 := by omega
  have j := (G v).mpr W
  have D : Â P + Ø [a, b, c] ∈ Æ (ᾋ n) := by
    simp only [Â, cons_bind, S, R, N] at full
    simp only [Â, Ø, ᾉ, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    convert full using 1
    abel
  apply (show (∃ Q : Ë (ᾋ n), Â Q ∈ Æ (ᾋ n) ∧
    Q.map ὡ = (5 ::ₘ 5 ::ₘ 0) + P.map ὡ) → _ by simp)
  apply Ū X q P [a, b, c] v D (by simp [M, K, J])
    (by simp [V, U, T])
  · rcases x with Y | hc
    · have h := (H v).mpr Y
      by_cases e : v ∈ c.἟ <;> simp [ľ, h, j, e]
    · have h := (E v).mpr hc
      by_cases e : v ∈ a.἟ <;> simp [ľ, h, j, e]
  · simp [j]
  · simp [Ù.἟, V, U, T]
lemma ņ {n : ℕ} (ᾐ : 15 ≤ n) (q : Ċ)
    (P : Ë (ᾋ n)) (A B C D : ὠ (Ὗ (ᾋ n))) (v : ᾋ n)
    (full : Â (A ::ₘ B ::ₘ C ::ₘ D ::ₘ P) ∈ Æ (ᾋ n))
    (hA : A.length = 4) (hB : B.length = 4) (hC : C.length = 4) (hD : D.length = 3)
    (ᾏ : v ∈ A.walk.support) (ᾎ : v ∈ B.walk.support) (ᾍ : v ∈ C.walk.support) :
    ∃ Q : Ë (ᾋ n), Â Q ∈ Æ (ᾋ n) ∧
      Q.map ὡ = 5 ::ₘ 5 ::ₘ 5 ::ₘ P.map ὡ := by
  obtain ⟨a, S, lena, W, H⟩ := î A
  have ᾌ : a.Ἶ.length = 3 := by omega
  obtain ⟨b, R, lenb, V, G⟩ := î B
  have Z : b.Ἶ.length = 3 := by omega
  obtain ⟨c, N, lenc, U, E⟩ := î C
  have Y : c.Ἶ.length = 3 := by omega
  obtain ⟨d, M, lend, T, memd⟩ := î D
  have X : d.Ἶ.length = 2 := by omega
  have j := (G v).mpr ᾎ
  have K := (H v).mpr ᾏ
  have J := (E v).mpr ᾍ
  have x : Â P + Ø [a, b, c, d] ∈ Æ (ᾋ n) := by
    simp only [Â, cons_bind, W, V, U, T] at full
    simp only [Â, Ø, ᾉ, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    convert full using 1
    abel
  apply (show (∃ Q : Ë (ᾋ n), Â Q ∈ Æ (ᾋ n) ∧
    Q.map ὡ = (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) + P.map ὡ) → _ by simp)
  apply Ū ᾐ q P [a, b, c, d] v x (by simp [S, R, N, M])
    (by simp [ᾌ, Z, Y, X])
  · by_cases e : v ∈ d.἟ <;> simp [ľ, K, j, J, e]
  · simp [j]
  · simp [Ù.἟, ᾌ, Z, Y, X]
lemma Ñ.Ἥ {k l : ℕ} (f : ᾋ k ↪ ᾋ l) (s : Ñ k)
    (m : ὖ ℕ) (E : ὖ (Ὑ (ᾋ k))) (D : s.ὀ m E = true) :
    ∃ t : Ñ l, t.ὀ m (E.map (Sym2.map f)) = true := by
  induction s generalizing E with
  | ὇ ps =>
    refine ⟨.὇ (ps.map (Ù.map f)), ?_⟩
    simp only [Ñ.ὀ, ᾆ, ᾊ] at D ⊢
    refine ⟨ᾃ.mpr ?_, ?_, (Ħ f ps).trans (ὥ _ D.2.2)⟩
    · intro p N
      obtain ⟨q,M,rfl⟩ := ᾀ.mp N
      obtain ⟨K,J⟩ := of_decide_eq_true (ᾃ.mp D.1 q M)
      exact decide_eq_true ⟨(ὲ f.injective).mpr K, by simpa [Ù.map] using J⟩
    · simpa [Ć,Ù.map,Function.comp_def] using D.2.1
  | Ὀ u v w next ih =>
    simp only [Ñ.ὀ, ᾆ, ᾊ] at D
    let F := E.map (Sym2.map f)
    have A (x : ᾋ l) (H : x ≠ f w) (G : Ã (f u) (f v) x F = 1) :
        ∃ t : Ñ l, t.ὀ m (F.map (Û (f u) (f v) (f w) x)) = true := by
      have C : x ∈ Set.range f := by
        by_contra off
        have h := ą f u v x off E
        change Ã (f u) (f v) x F = 0 at h
        omega
      obtain ⟨z,rfl⟩ := C
      have L : Ã u v z E = 1 := (Ď f u v z E).symm.trans G
      rw [show F.map (Û (f u) (f v) (f w) (f z)) = _ from ī f u v w z E]
      exact ih z _ (D.2 z (λ e => H (ὥ f e)) L)
    let B (x : ᾋ l) := if h : x ≠ f w ∧ Ã (f u) (f v) x F = 1 then
      (A x h.1 h.2).choose else Ñ.὇ []
    refine ⟨.Ὀ (f u) (f v) (f w) B, ?_⟩
    simp only [Ñ.ὀ, ᾆ, ᾊ]
    refine ⟨⟨λ h => D.1.1 (f.injective h), (Ď ..).trans D.1.2⟩, ?_⟩
    intro x h G
    simpa only [B, dif_pos (show x ≠ f w ∧ Ã (f u) (f v) x F = 1 from ⟨h,G⟩)]
      using (A x h G).choose_spec
abbrev ý (k : ℕ) (m : ὖ ℕ) :=
  {E : ὖ (Ὑ (ᾋ k)) // ∃ s : Ñ k, s.ὀ m E = true}
def ἖ {k : ℕ} {m : ὖ ℕ} (x : ὘ (ý k m))
    (z : ὘ ℕ) (j : ὘ (὘ Ὓ)) : Prop :=
  ∀ (q : ὘ (Ù (ᾋ k))) (v : ᾋ k), (q.map λ p => p.Ἶ.length + 1) = z →
    q.all Ù.Ἷ = true → ľ q v ∈ j → (Ø q).Nodup →
    ∃ c ∈ x, ∃ f : ᾋ k ↪ ᾋ k, Ø q = c.val.map (Sym2.map f)
lemma ĩ {k : ℕ} {m src allowed} (g : ὘ (ý k m))
    (h : ἖ g src allowed) : Η (k := k) src allowed m := by
  intro j v A q z C
  obtain ⟨c,_,f,B⟩ := h j v A q z C
  obtain ⟨s,u⟩ := c.property
  rw [B]
  exact s.Ἥ f m c.val u
lemma ő : ∀ a b c : ᾋ 8, a < b → b < c → (Ð a b c).Nodup →
    ∃ s : Ñ 8, s.ὀ (4 ::ₘ 5 ::ₘ 0) (Ð a b c) = true := by
  intro a b c q k g
  obtain ⟨f, h|h|h|h⟩ := ἑ a b c q k g
  · rw [h]; exact ἄ.Ἥ ⟨ϡ a b c, f⟩ _ _ ἕ
  · rw [h]; exact ἃ.Ἥ ⟨ϡ a b c, f⟩ _ _ ἔ
  · rw [h]; exact ἂ.Ἥ ⟨ϡ a b c, f⟩ _ _ ἓ
  · rw [h]; exact ἁ.Ἥ ⟨ϡ a b c, f⟩ _ _ ἒ
lemma ŭ {n : ℕ} (j : 15 ≤ n) (P : Ë (ᾋ n)) (A B C : Ì n)
    (u : ᾋ n) (f : Ö (A ::ₘ B ::ₘ C ::ₘ P))
    (E : A.length = 3) (D : B.length = 3) (z : C.length = 3)
    (q : u ∈ Á A) (k : u ∈ Á B) : Ô n (4 ::ₘ 5 ::ₘ lengths P) := by
  obtain ⟨Q, v, w⟩ := Ž j P A B C u ((Í _).mp f) E D z
    (έ (὿.mp q))
    (έ (὿.mp k)) ő
  exact ⟨Q, (Í _).mpr v, w⟩
structure ť (n : ℕ) : Prop where
  ἴ (P : ὖ (Ì n)) (a b : Ì n) :
    Ö (a ::ₘ b ::ₘ P) → a.length + 2 ≤ b.length →
    2 ≤ (Á a ∩ Á b).card →
    Ô n ((a.length + 1) ::ₘ (b.length - 1) ::ₘ lengths P)
  ἰ (r : ὖ ℕ) (a b : ℕ) :
    3 ≤ a → 3 + a ≤ b → b < n → 3 + a + b ≤ n + 1 →
    Ô n (3 ::ₘ a ::ₘ b ::ₘ r) → Ô n ((3 + a) ::ₘ b ::ₘ r)
  ἱ (P : ὖ (Ì n)) (a b c d : Ì n) (v : ᾋ n) :
    Ö (a ::ₘ b ::ₘ c ::ₘ d ::ₘ P) →
    a.length = 4 → b.length = 4 → c.length = 4 → d.length = 3 →
    v ∈ Á a → v ∈ Á b → v ∈ Á c →
    Ô n (5 ::ₘ 5 ::ₘ 5 ::ₘ lengths P)
  ἲ (P : ὖ (Ì n)) (a b c : Ì n) (v : ᾋ n) :
    Ö (a ::ₘ b ::ₘ c ::ₘ P) → a.length = 4 → b.length = 3 → c.length = 3 →
    v ∈ Á b → (v ∈ Á a ∨ v ∈ Á c) →
    Ô n (5 ::ₘ 5 ::ₘ lengths P)
lemma Ĩ (f : ∀ n, Odd n → 15 ≤ n → ť n) :
    ì := by
  apply ŀ
  intro n j k
  have r := f n j k
  exact ⟨r.ἴ, r.ἰ, ΢ k,
    r.ἱ, r.ἲ, ŭ k⟩
structure ϒ (n : ℕ) : Prop where
  ἴ (P : ὖ (Ì n)) (a b : Ì n) :
    Ö (a ::ₘ b ::ₘ P) → a.length + 2 ≤ b.length →
    2 ≤ (Á a ∩ Á b).card →
    Ô n ((a.length + 1) ::ₘ (b.length - 1) ::ₘ lengths P)
  ἰ (r : ὖ ℕ) (a b : ℕ) :
    3 ≤ a → 3 + a ≤ b → b < n → 3 + a + b ≤ n + 1 →
    Ô n (3 ::ₘ a ::ₘ b ::ₘ r) → Ô n ((3 + a) ::ₘ b ::ₘ r)
lemma Ŀ (k : ∀ n, Odd n → 15 ≤ n → ϒ n)
    (s : Ĝ) (j : Ċ) :
    ì := by
  apply Ĩ
  intro n R z
  have r := k n R z
  refine ⟨r.ἴ, r.ἰ, ?_, ?_⟩
  · intro P A B C D v E K J H S N q M
    obtain ⟨Q,F,G⟩ := ņ z j P A B C D v
      ((Í _).mp E) K J H S
      (έ (὿.mp N))
      (έ (὿.mp q))
      (έ (὿.mp M))
    exact ⟨Q, (Í _).mpr F, G⟩
  · intro P A B C v E K J H q u
    obtain ⟨Q,F,G⟩ := ş z s P A B C v
      ((Í _).mp E) K J H
      (έ (὿.mp q))
      (u.imp (λ h => έ (὿.mp h))
        (λ h => έ (὿.mp h)))
    exact ⟨Q, (Í _).mpr F, G⟩
abbrev Þ := ᾋ 15
abbrev ė := ὖ (Ὑ Þ)
abbrev Ü := ὘ (Þ × Þ)
abbrev ç (E : ė) (f : Þ → Þ) := E.map (Sym2.map f)
def Đ (E : ė) := E.Nodup ∧ ∀ e ∈ E, ¬e.IsDiag
lemma Λ {E : ė} (f : Þ → Þ) (b : Đ (ç E f)) : Đ E :=
  ⟨b.1.of_map _, λ _ c g => b.2 _ (Multiset.mem_map_of_mem _ c) g.map⟩
def Θ {m} (B : ὘ (ý 15 m)) (E : ė) := ∃ c ∈ B, ∃ f : Þ ↪ Þ, E = ç c.val f
def Ϸ {m} (B : ὘ (ý 15 m)) (E : ė) := ∀ f : Þ → Þ, Đ (ç E f) → Θ B (ç E f)
def Ĵ (i j x : Þ) := if x = j then i else x
def Ϻ (w : ℕ) (x : Þ) : Þ := ⟨(w / 16 ^ x.val % 16) % 15, Nat.mod_lt _ (by decide)⟩
def Α (p : Þ × Þ) : Ὑ Þ := s(p.1, p.2)
def Ò (L : Ü) : ė := ↑(L.map Α)
def Ľ (a b : Þ) : Þ × Þ := if a ≤ b then (a, b) else (b, a)
def Ĉ (f : Þ → Þ) (p : Þ × Þ) : Þ × Þ := Ľ (f p.1) (f p.2)
lemma ŧ (E : ė) (f g : Þ → Þ) : ç (ç E f) g = ç E (g ∘ f) := by
  simp only [ç, Multiset.map_map, ᾇ, Sym2.map_map]
lemma ġ (a b : Þ) : Α (Ľ a b) = s(a, b) := by
  unfold Ľ Α; split <;> first | rfl | exact Ὣ
lemma ϋ (f : Þ → Þ) (L : Ü) : Ò (L.map (Ĉ f)) = ç (Ò L) f := by
  simp only [Ò, ç, ᾈ, Multiset.map_coe, ᾇ, Ĉ, ġ]; rfl
def Ĕ (n : ℕ) : Þ := ⟨n % 15, Nat.mod_lt _ (by decide)⟩
def Ŝ {α : Type*} [BEq α] : ὘ α → Ὓ
  | [] => true
  | x :: b => !b.any (· == x) && Ŝ b
lemma Ő {α : Type*} [BEq α] [LawfulBEq α] : ∀ {l : ὘ α}, Ŝ l = true ↔ l.Nodup
  | [] => by simp [Ŝ]
  | x :: xs => by simp only [Ŝ, ᾆ, Bool.not_eq_true', List.any_eq_false, beq_iff_eq, ὾, Ő]; grind
def Ĳ (L : Ü) : Ὓ := L.all (λ p => p.1 != p.2) && Ŝ L
lemma ϥ (L : Ü) (h : Đ (Ò L)) : Ĳ L = true := by
  simp only [Ĳ, ᾆ, ᾃ, bne_iff_ne, Ő]
  exact ⟨λ p g => h.2 (Α p) (List.mem_map_of_mem g), List.Nodup.of_map Α h.1⟩
def ê : ℕ → ℕ → Ü
  | 0, _ => []
  | k + 1, w => (Ĕ (w % 16), Ĕ ((w / 16) % 16)) :: ê k (w / 256)
def ϟ (w : ℕ) : Ù Þ :=
  ⟨Ĕ (w % 16), [Ĕ ((w / 16) % 16), Ĕ ((w / 256) % 16), Ĕ ((w / 4096) % 16), Ĕ ((w / 65536) % 16)]⟩
def Ł : ℕ → ℕ → ὘ (Ù Þ)
  | 0, _ => []
  | k + 1, w => ϟ w :: Ł k (w / 1048576)
def Ἀ : ὘ (Ù Þ) := Ł 224 0x845206452069120694509761049230498109832081650894707421064810893218942023910985427641089450892308924079240798407981072150418204152082170821605142072310871308321075610581206412073240871607546061420682306871067850763216742165120567103261031420432107ba507ba6078210873209ab809ab608792098760a1250a95217254087a506752087a408a1209a8208a9409874089270842609326067930874206721086570981605912081320983214891087210876503542154231842306234087640751205823048120417204672067810548106873057230562405612041620987109456023a10a28909a160a325098450762509426089620879504512085470932406241072640413205321054610ac890acb70acb909813054832a23809a521842506742067240692509123091250912605923082450954709827087630654108427038120541207245046120627407523056230761204312078560a9421a12308125087240421306451078120652109b7809ba806a920625409a78078130672509238094270932707456054320423109a4219a120832503291081260764209ba608326091240623103241067230712305123042910891205241065420812704523064210ba230512405214075420872308124067320784506145081230612309678041230742306791052130981208762098230523108712087610985606245065230872506423083270764507823045210671205421054230
def þ : ℕ → ℕ → ὘ (Ù Þ) × ℕ
  | 0, w => ([], w)
  | k + 1, w =>
    if w % 16 == 14 then
      let r := þ k (w / 16777216)
      (ϟ (w / 16) :: r.1, r.2)
    else
      let r := þ k (w / 256)
      (Ἀ.getD (w % 16 + 14 * ((w / 16) % 16)) ⟨0, [0, 0, 0, 0]⟩ :: r.1, r.2)
def ἗ : ℕ → ℕ → ὘ Þ × ℕ
  | 0, w => ([], w)
  | f + 1, w => if w % 16 == 0 then ([], w / 16) else
    let r := ἗ f (w / 16); (Ĕ (w % 16 - 1) :: r.1, r.2)
def Ŵ (a : Þ) : ὘ Þ → Þ → Ü
  | [], b => [Ľ a b]
  | x :: c, b => Ľ a x :: Ŵ x c b
def ō (b : ὘ (Ù Þ)) : Ü := b.flatMap λ p => Ŵ p.first p.Ἶ p.first
def ξ (a b : Þ) (L : Ü) : ℕ :=
  L.countP λ p => (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)
def ϴ (u v x : Þ) (L : Ü) : ℕ :=
  if x == u || x == v then 0 else ξ u x L + ξ v x L
def ϳ (u v x : Þ) : Þ := if x == u then v else if x == v then u else x
def ĥ (u v w z : Þ) (p : Þ × Þ) : Þ × Þ :=
  if p.1 == w || p.1 == z || p.2 == w || p.2 == z then
    Ľ (ϳ u v p.1) (ϳ u v p.2)
  else Ľ p.1 p.2
lemma Ϣ (L : Ü) : Ò (L.map λ p => Ľ p.1 p.2) = Ò L := by
  simp only [Ò, ᾈ, ᾇ, ġ]; rfl
lemma ϙ (a b : Þ) (f : ὘ Þ) : Ò (Ŵ a f b) = À a f b := by
  induction f generalizing a with
  | nil => simp [Ŵ, Ò, À, ġ]
  | cons x f j => simp [Ŵ, Ò, À, ġ, ← j x]
lemma ż (j : ὘ (Ù Þ)) : Ò (ō j) = Ø j := by
  induction j with
  | nil => rfl
  | cons p j k =>
    simp only [ō, Ø, List.flatMap_cons, ᾉ, List.sum_cons, Ò, List.map_append, ← Multiset.coe_add, Ù.edges]
    exact congrArg₂ (· + ·) (ϙ ..) k
lemma ψ (a b : Þ) (L : Ü) : ξ a b L = (Ò L).count s(a, b) := by
  induction L with
  | nil => rfl
  | cons p j k =>
    rcases p with ⟨x, y⟩
    have A : (Ò ((x, y) :: j)).count s(a, b) = (if s(x, y) = s(a, b) then 1 else 0) + (Ò j).count s(a, b) := by
      change (s(x, y) ::ₘ Ò j).count s(a, b) = _
      rw [count_cons]; by_cases z : s(a, b) = s(x, y) <;> simp [z, eq_comm]; omega
    rw [A, ← k]; unfold ξ; rw [List.countP_cons]
    have h2 : (((x == a && y == b) || (x == b && y == a)) = true) ↔ s(x, y) = s(a, b) := by
      simp [Sym2.eq, Sym2.rel_iff']
    split_ifs <;> simp_all; omega
lemma ϧ (u v x : Þ) (L : Ü) : ϴ u v x L = Ã u v x (Ò L) := by
  unfold ϴ Ã Å
  rw [ψ, ψ]
  by_cases j : x = u <;> by_cases g : x = v <;> simp [j, g]
lemma Ϫ (u v w z : Þ) (p : Þ × Þ) : Α (ĥ u v w z p) = Û u v w z (Α p) := by
  rcases p with ⟨a, b⟩
  have j (x : Þ) : ϳ u v x = Equiv.swap u v x := by
    unfold ϳ; by_cases D : x = u <;> by_cases C : x = v <;> simp [Equiv.swap_apply_def, D, C]
  change Α (ĥ u v w z (a, b)) = Û u v w z s(a, b)
  simp only [ĥ, Û, Sym2.lift_mk]
  by_cases h : a = w ∨ a = z ∨ b = w ∨ b = z
  · have A : ((a == w || a == z || b == w || b == z) = true) := by simp; tauto
    simp only [A, ↓reduceIte, if_pos h, ġ, j]
  · have A : ((a == w || a == z || b == w || b == z) = false) := by simp; tauto
    simp only [A, Bool.false_eq_true, ↓reduceIte, if_neg h, ġ]
lemma ϊ (u v w z : Þ) (L : Ü) :
    Ò (L.map (ĥ u v w z)) = (Ò L).map (Û u v w z) := by
  simp [Ò, List.map_map, Function.comp_def, Ϫ]
def Γ (b : Ü → ℕ → Ὓ × ℕ) (u v w : Þ) (L : Ü) :
    ὘ Þ → ℕ → Ὓ × ℕ
  | [], s => (true, s)
  | z :: c, s =>
    let r := b (L.map (ĥ u v w z)) s
    if !r.1 then (false, r.2) else Γ b u v w L c r.2
def Ś (j : ℕ) : ℕ → Ü → ℕ → Ὓ × ℕ
  | 0, _, s => (false, s)
  | fuel + 1, L, s =>
    if s % 16 == 15 then
      let u := Ĕ ((s / 16) % 16)
      let v := Ĕ ((s / 256) % 16)
      let w := Ĕ ((s / 4096) % 16)
      let dz := ἗ 16 (s / 65536)
      let k := Γ (Ś j fuel) u v w L dz.1 dz.2
      let c := (List.finRange 15).all λ z =>
        (z == w || ϴ u v z L != 1) || dz.1.any (· == z)
      (u != v && ϴ u v w L == 1 && c && k.1, k.2)
    else
      let r := þ j s
      (r.1.all (λ p => Ŝ (p.first :: p.Ἶ)) &&
       (ō r.1).isPerm (L.map λ p => Ľ p.1 p.2), r.2)
lemma Ĭ : ∀ k w p, p ∈ Ł k w → p.Ἶ.length = 4
  | 0, _, _, h => by cases h
  | k + 1, w, p, h => by
    rcases ᾁ.mp h with rfl | h
    · rfl
    · exact Ĭ k _ p h
lemma ı : ∀ k w, (þ k w).1.length = k ∧ ∀ p ∈ (þ k w).1, p.Ἶ.length = 4
  | 0, _ => ⟨rfl, λ _ h => by cases h⟩
  | k + 1, w => by
    unfold þ
    split
    · obtain ⟨v, j⟩ := ı k (w / 16777216)
      exact ⟨by simp [v], λ p hp => by rcases ᾁ.mp hp with rfl | hp; rfl; exact j p hp⟩
    · obtain ⟨v, j⟩ := ı k (w / 256)
      refine ⟨by simp [v], λ p hp => ?_⟩
      rcases ᾁ.mp hp with rfl | hp
      · simp only [List.getD_eq_getElem?_getD]
        cases z : Ἀ[w % 16 + 14 * (w / 16 % 16)]? with
        | none => rfl
        | some q => exact Ĭ 224 _ q (List.mem_of_getElem? z)
      · exact j p hp
lemma ś {M : ὖ ℕ} (g : Ü → ℕ → Ὓ × ℕ)
    (j : ∀ L s, (g L s).1 = true → ∃ st : Ñ 15, st.ὀ M (Ò L) = true)
    (u v w : Þ) (L : Ü) : ∀ k s, (Γ g u v w L k s).1 = true →
      ∀ z ∈ k, ∃ st : Ñ 15, st.ὀ M (Ò (L.map (ĥ u v w z))) = true
  | [], _, _, _, hm => by cases hm
  | z0 :: k, s, A, z, hz => by
    simp only [Γ] at A
    by_cases C : (g (L.map (ĥ u v w z0)) s).1 = true
    · simp only [C, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at A
      rcases ᾁ.mp hz with rfl | hz
      · exact j _ _ C
      · exact ś g j u v w L k _ A z hz
    · simp [C] at A
lemma ř (k : ℕ) : ∀ fuel L s, (Ś k fuel L s).1 = true →
    ∃ st : Ñ 15, st.ὀ (replicate k 5) (Ò L) = true
  | 0, _, _, h => by simp [Ś] at h
  | fuel + 1, L, s, h => by
    unfold Ś at h
    split at h
    · simp only [ᾆ, bne_iff_ne, beq_iff_eq, ᾃ] at h
      rcases h with ⟨⟨⟨K, hw⟩, J⟩, N⟩
      let u := Ĕ ((s / 16) % 16)
      let v := Ĕ ((s / 256) % 16)
      let w := Ĕ ((s / 4096) % 16)
      have D : ∀ z : Þ, z ≠ w → Ã u v z (Ò L) = 1 →
          ∃ st : Ñ 15, st.ὀ (replicate k 5) ((Ò L).map (Û u v w z)) = true := by
        intro z C G
        have U := J z (List.mem_finRange z)
        rw [← ϧ] at G
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, List.any_eq_true] at U
        obtain (rfl | hne) | ⟨z', hz', rfl⟩ := U
        · exact absurd rfl C
        · exact absurd G hne
        · rw [← ϊ]
          exact ś _ (ř k fuel) u v w L _ _ N z' hz'
      refine ⟨.Ὀ u v w λ z => if hh : z ≠ w ∧ Ã u v z (Ò L) = 1 then
        (D z hh.1 hh.2).choose else .὇ [], ?_⟩
      simp only [Ñ.ὀ, ᾆ, ᾊ]
      refine ⟨⟨K, by rwa [← ϧ]⟩, λ z C G => ?_⟩
      simpa only [dif_pos (And.intro C G)] using (D z C G).choose_spec
    · simp only [ᾆ, ᾃ, Ő] at h
      rcases h with ⟨M, F⟩
      obtain ⟨H, j⟩ := ı k s
      refine ⟨.὇ (þ k s).1, ?_⟩
      simp only [Ñ.ὀ, ᾆ, ᾃ, ᾊ]
      refine ⟨λ p S => by simp [Ù.Ἷ, M p S, j p S], ?_, ?_⟩
      · have : (þ k s).1.map (λ p => p.Ἶ.length + 1) = List.replicate k 5 := by
          apply List.ext_getElem (by simp [H])
          intro i T _
          simp only [List.getElem_map, List.getElem_replicate]
          have hi' : i < (þ k s).1.length := by simp at T; exact T
          have := j _ (List.getElem_mem hi'); omega
        rw [Ć, this, coe_replicate]
      · rw [← ż, ← Ϣ L]
        exact Quot.sound ((List.isPerm_iff.mp F).map _)
def Ϩ (L : Ü) : ℕ := L.foldl (λ m p => max m (max p.1.val p.2.val)) 0
lemma ἅ (L : Ü) : ∀ p ∈ L, p.1.val ≤ Ϩ L ∧ p.2.val ≤ Ϩ L := by
  have A : ∀ (j : ℕ) (L : Ü),
      (j ≤ L.foldl (λ m p => max m (max p.1.val p.2.val)) j) ∧
      ∀ p ∈ L, p.1.val ≤ L.foldl (λ m p => max m (max p.1.val p.2.val)) j ∧
               p.2.val ≤ L.foldl (λ m p => max m (max p.1.val p.2.val)) j := by
    intro j L
    induction L generalizing j with
    | nil => exact ⟨le_rfl, λ _ h => by cases h⟩
    | cons p ps B =>
      obtain ⟨k, C⟩ := B (max j (max p.1.val p.2.val))
      refine ⟨(le_max_left ..).trans k, λ q hq => ?_⟩
      rcases ᾁ.mp hq with rfl | hq
      · exact ⟨((le_max_left ..).trans (le_max_right ..)).trans k,
               ((le_max_right ..).trans (le_max_right ..)).trans k⟩
      · exact C q hq
  exact (A 0 L).2
def ϵ (j s b : ℕ) : Þ → Þ :=
  let c (x : Þ) : Þ := Ĕ (if x.val < j then x.val else x.val + 1)
  if 130 ≤ b then c
  else if s % 16 == 15 then
    let a := (s / 16) % 16; let d := (s / 256) % 16
    λ x => c (if x.val == a then Ĕ d else if x.val == d then Ĕ a else x)
  else Ϻ s
def ϰ (g : ὘ Ü) (k : ℕ) (L : Ü) (j : ℕ) : ℕ → ℕ → Ὓ × ℕ
  | 0, s => (true, s)
  | i + 1, s =>
    let r := ϰ g k L j i s
    if !r.1 then (false, r.2)
    else
      let Q := L.map (Ĉ (Ĵ (Ĕ i) (Ĕ j)))
      if !Ĳ Q then (true, r.2)
      else
        let b := r.2 % 256
        let c := if 130 ≤ b then b - 130 else b
        match g[c]? with
        | none => (false, 0)
        | some y =>
          let t := r.2 / 256
          let q := if 130 ≤ b then 0 else if t % 16 == 15 then 3 else Ϩ y + 1
          (c < k && Q.isPerm (y.map (Ĉ (ϵ j t b))), t / 16 ^ q)
def ἇ (b : ὘ Ü) (c : ℕ) (L : Ü) : ℕ → ℕ → Ὓ × ℕ
  | 0, s => (true, s)
  | j + 1, s =>
    let r := ἇ b c L j s
    if !r.1 then (false, r.2)
    else ϰ b c L j j r.2
lemma ύ (z : ὘ Ü) (A : ℕ) (L : Ü) (j : ℕ) :
    ∀ m s, (ϰ z A L j m s).1 = true → ∀ i < m,
      let Q := L.map (Ĉ (Ĵ (Ĕ i) (Ĕ j)))
      Ĳ Q = true → ∃ c < A, ∃ C, z[c]? = some C ∧ ∃ g : Þ → Þ, Q.isPerm (C.map (Ĉ g)) = true
  | 0, _, _, _, F, _ => by omega
  | m + 1, s, h, i, F, E => by
    simp only [ϰ] at h
    split at h
    · simp at h
    · rename_i hok
      have hok' : (ϰ z A L j m s).1 = true := by simp_all
      by_cases D : i < m
      · exact ύ z A L j m s hok' i D E
      · have : m = i := by omega
        subst this
        simp only [E, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        let b := (ϰ z A L j m s).2 % 256
        let c := if 130 ≤ b then b - 130 else b
        cases hlc : z[c]? with
        | none => simp [c, b, hlc] at h
        | some C =>
          simp only [c, b, hlc, ᾆ, ᾊ] at h
          exact ⟨c, h.1, C, hlc, ϵ j ((ϰ z A L j m s).2 / 256) b, h.2⟩
lemma ό (f : ὘ Ü) (q : ℕ) (L : Ü) :
    ∀ k s, (ἇ f q L k s).1 = true → ∀ i j, i < j → j < k →
      let Q := L.map (Ĉ (Ĵ (Ĕ i) (Ĕ j)))
      Ĳ Q = true → ∃ c < q, ∃ cl, f[c]? = some cl ∧ ∃ g : Þ → Þ, Q.isPerm (cl.map (Ĉ g)) = true
  | 0, _, _, _, _, _, hj, _ => by omega
  | k + 1, s, h, i, j, z, hjk, A => by
    simp only [ἇ] at h
    split at h
    · simp at h
    · rename_i hok
      have hok' : (ἇ f q L k s).1 = true := by simp_all
      by_cases w : j < k
      · exact ό f q L k s hok' i j z w A
      · have : k = j := by omega
        subst this
        exact ύ f q L k k _ h i z A
def ö (g ne : ℕ) (b : ὘ Ü) (p : ℕ × ℕ) : Ὓ :=
  let L := ê ne p.1
  let k := Ϩ L + 1
  let c := Ś g 20 L (p.1 / 16 ^ (2 * ne))
  c.1 && k ≤ 15 && (ἇ b p.2 L k c.2).1
lemma Ķ {V ne : ℕ} (A : ὘ ℕ)
    (ᾍ : (A.zipIdx 0).all (ö V ne (A.map (ê ne))) = true) :
    ∃ B : ὘ (ý 15 (replicate V 5)),
      ∀ C (h : C < A.length), Ϸ B (Ò (ê ne (A[C]'h))) := by
  let G := A.map (ê ne)
  have K : ∀ C (h : C < A.length), ö V ne G (A[C]'h, C) = true := by
    intro C h
    exact ᾃ.mp ᾍ _ (by rw [List.mem_zipIdx_iff_getElem?]; simp [h])
  have hst' : ∀ d ∈ A, ∃ s : Ñ 15, s.ὀ (replicate V 5) (Ò (ê ne d)) = true := by
    intro d ᾐ
    obtain ⟨C, D, rfl⟩ := List.getElem_of_mem ᾐ
    have ᾔ := K C D
    simp only [ö, ᾆ] at ᾔ
    exact ř V 20 _ _ ᾔ.1.1
  let B : ὘ (ý 15 (replicate V 5)) :=
    A.attach.map λ ⟨d, ᾐ⟩ => ⟨Ò (ê ne d), hst' d ᾐ⟩
  refine ⟨B, λ C => ?_⟩
  induction C using Nat.strong_induction_on with
  | h C ᾕ =>
    intro D f Z
    let d := A[C]'D
    let L := ê ne d
    let k := Ϩ L + 1
    have U := K C D
    simp only [ö, ᾆ, ᾊ] at U
    have W : k ≤ 15 := U.1.2
    let g (i : ᾋ k) := f (i.castLE W)
    by_cases inj : Function.Injective g
    · obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE W) g (Fin.castLE_injective W) inj
      have ᾒ : (⟨Ò L, hst' d (List.getElem_mem D)⟩ : ý 15 _) ∈ B :=
        ᾀ.mpr ⟨⟨d, List.getElem_mem D⟩, List.mem_attach _ _, rfl⟩
      refine ⟨_, ᾒ, σ.toEmbedding, ?_⟩
      apply Multiset.map_congr rfl
      intro e ᾙ
      obtain ⟨p, ᾘ, rfl⟩ := ᾀ.mp (show e ∈ L.map Α from ᾙ)
      apply Sym2.map_congr
      intro v ᾗ
      have hmv := ἅ L p ᾘ
      have hv' : v.val < k := by rcases Sym2.mem_iff.mp ᾗ with rfl | rfl <;> omega
      exact (hσ ⟨v.val, hv'⟩).symm
    · simp only [Function.Injective] at inj; push Not at inj
      obtain ⟨i, j, eq, Y⟩ := inj
      obtain ⟨a, b, ᾓ, ᾎ⟩ : ∃ a b : ᾋ k, a < b ∧ g a = g b :=
        (lt_or_gt_of_ne Y).elim (λ h => ⟨i, j, h, eq⟩) (λ h => ⟨j, i, h, eq.symm⟩)
      have J (x : ᾋ k) : Ĕ x.val = x.castLE W := Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_le x.isLt W))
      let Q := L.map (Ĉ (Ĵ (Ĕ a.val) (Ĕ b.val)))
      have H : ç (Ò Q) f = ç (Ò L) f := by
        rw [ϋ, ŧ]; congr 1; funext x
        rw [J, J]
        by_cases ᾖ : x = b.castLE W
        · subst x; simpa [Ĵ, g] using ᾎ
        · simp [Ĵ, ᾖ]
      have R : Đ (ç (Ò Q) f) := H.symm ▸ Z
      have ᾌ : Ĳ Q = true := ϥ Q (Λ f R)
      obtain ⟨c, ᾒ, ᾚ, X, w, T⟩ := ό G C L k _ U.2 a.val b.val ᾓ b.isLt ᾌ
      have hc' : c < A.length := by omega
      have ᾑ : ᾚ = ê ne (A[c]'hc') := by
        simp [G, hc'] at X; exact X.symm
      subst ᾑ
      have ᾏ : Ò Q = ç (Ò (ê ne (A[c]'hc'))) w := by
        rw [← ϋ]; exact Quot.sound ((List.isPerm_iff.mp T).map _)
      rw [ᾏ, ŧ] at R H
      exact H ▸ ᾕ c ᾒ hc' (f ∘ w) R
lemma Ŧ (v : ὘ (Ù Þ)) (Ἷ : v.all Ù.Ἷ = true)
    (z : (Ø v).Nodup) : Đ (Ø v) := by
  refine ⟨z,?_⟩
  clear z
  induction v with
  | nil => simp [Ø]
  | cons p v E =>
    obtain ⟨A,F⟩ := Bool.and_eq_true_iff.mp Ἷ
    obtain ⟨C,_,eq⟩ := ã p.first p.Ἶ (of_decide_eq_true A).1 (of_decide_eq_true A).2
    change ∀ e ∈ p.edges + Ø v, ¬ e.IsDiag
    intro e G
    rcases Multiset.mem_add.mp G with h|h
    · rw [show p.edges = _ from eq.symm] at h
      induction e using Ὤ with
      | _ x y => exact (C.walk.adj_of_mem_edges h).ne
    · exact E F _ h
lemma Ψ (p : Ù Þ) (z : Þ) (j : z ∈ p.἟) :
    ∃ l : ὘ Þ, l.length = p.Ἶ.length ∧ p.edges = À z l z := by
  obtain ⟨u,r⟩ := p
  rcases ᾁ.mp j with rfl|h
  · exact ⟨r,rfl,rfl⟩
  · obtain ⟨L,R,rfl⟩ := List.append_of_mem h
    refine ⟨R ++ u :: L,by simp; omega,?_⟩
    change À u (L ++ z :: R) u = _
    rw [á,á,add_comm]
lemma Ἇ (p : Ù Þ) (z : Þ) (j : z ∈ p.἟) (h : p.Ἶ.length + 1 = 3) :
    ∃ a b, p.edges = À z [a,b] z := by
  obtain ⟨l,hl,e⟩ := Ψ p z j
  exact ⟨_,_,List.eq_getElem_of_length_eq_two l (by omega) ▸ e⟩
lemma Ϧ (p : Ù Þ) (z : Þ) (j : z ∈ p.἟) (h : p.Ἶ.length + 1 = 4) :
    ∃ a b c, p.edges = À z [a,b,c] z := by
  obtain ⟨l,hl,e⟩ := Ψ p z j
  exact ⟨_,_,_,List.eq_getElem_of_length_eq_three l (by omega) ▸ e⟩
lemma Φ {m} {B : ὘ (ý 15 m)} {E F : ė}
    (b : Ϸ B E) (f : Þ → Þ) (g : Đ F) (h : ç E f = F) :
    Θ B F := h ▸ b f (h.symm ▸ g)
def Ϗ : ὘ ℕ := [0xc8c743423241312140302010,0x8231520ec743523251312140302010,0x51630e5761530e5761340e2d0763130f43615121605040302010,0x52134001835735610e65534361312140302010,0x43f018343f018343620e32510e43520ec99032510e0765231f43625261512140302010,0x36120e43510e63534361512140302010,0x53127400254127300257431200252437100257ca5776510e9173410e5853410e5856410e0865163f0865310f76654321705040302010,0x56342100365f0343f058765f0452437100243f0385cb43710e0243510e0246510e0865063f76654371512140302010,0x316520404415620304346510202345620104346512002315720404417520304347510202345720104347512002316720404417620304347610202346720104347612002923076421e59cd920854260f57240e19cc9367321e57240e0754270f925a57642e5957632e920854260f0873051f76756542322140302010,0x326140503235061403624531004327140503235071403724531004346720104536720104307971630e7a71630e010763043fcd45610ecd790865360f76543271612150403010,0x31624050531625040563451200231724050531725040537451200234761020253761020274562e2d5b2d74532e62150e0754150f3156210e31010863064f76547262322150403010,0x5671234007567124300756743120078988658123400765812430076584312007658432100765f0678512340077851243007587431200776f0776f068761234007678124300721f0775f0775f0678340e9158340e5876340e910864186f56340e4d56740e4d0975073f61850e43720ed043720e61340e58720e0974271fd05cd0570852063f58340e76520e56340e78520e58740e76520e0975073f0973051f87768565432140302010,0x3217640507321675040767541230098c8b123456700632186405073216850407685412300976f0a8b123685400632187405073218750407785412300976f0a76f0912345870068a43f083195009667830e950854182fd254710e00d19454710e0954172fd2ca59d194ca0974172f0986064f87867654322150403010]
def Ἆ : ὘ ℕ := [0x61540ec87a545342326151413121605040302010,0x45630ed37a655463534232614121605040302010,0x8261730e7b01547342327161413121605040302010,0x838245730ed37a755473534232614121605040302010,0x5c8c7766454434232413121705040302010,0x7425130008245130e377a766454534232513121705040302010,0x76130e46320e01766454634232613121705040302010,0x46730e71320e01766454734232713121705040302010,0x742513000005846510e766564544232615121705040302010,0x24537100157640e3024510e767564544232715121705040302010,0x76230e46520e01766564546252423221705040302010,0x1435720003574120005a9701767564547252423221705040302010,0x74130e64320e01746454434232413121706050302010,0x74530e51320e26746454534232513121706050302010,0x57640e16cb47532e05cb56742ed42d0543150f767565746454423221706050302010,0xd49132756564544232614121706050302010,0x87140e005887540e30d3d51660d5d660d55d17076543170f875442326141218070605040302010,0x76325410028486325410028478140e000278160e0047120e78160e00980753071f875442328171614121605040302010,0x7532614003857561324002848532614003858561324002841b42830e73210e1b47830e73210e1bd638710e0952072f875483734232614121605040302010,0x2776820e262786720e2686230e37030987520f867664544232218070605040302010,0x8988878631f028405613d766454834232813121705040302010,0x6532714002868573124002059932768464544232814121705040302010,0x8b8a8731f0387325410022d3745810e768564544232815121705040302010,0x8a8831f02005846810e867664544232816121705040302010,0x8b6532714002898573124003004d46710e877664544232817121705040302010]
def Ἅ : ὘ ℕ := [0x8d8c817354200283715420029a3703768564548252423221705040302010,0x8c76230e46820e01867664548262423221705040302010,0x8d81547320028354712002049701877664548272423221705040302010,0x651273400265327140028512734002853271400287654e165c47632e1c5ccc1c46230e0643160f877684746454423221705040302010,0x76531240088c8a8712543002873254100285670e005c45632e76850e5c65421e76850e46230e0943160f867685656454423221705040302010,0x31f098d8b817354200383547120039c009b67854e53240e9b67854e75240e2d0943150f877685756454423221705040302010,0x5ba0607ca060629d600874140f845472624232218070605040302010,0x54623710045472631004453160720a543162700a5d6133548372624232813121706050302010,0x547162300a546132700a543162700a28407d84721e407d84621e4072410e0987340f845472624232814121706050302010,0x652437100d65f0d8f8e1683120e5074231e615064231e6174510e0987510f746454834232813121706050302010,0x8e16d795847464544232814121706050302010,0x643251700674326150068f16d850857464544232815121706050302010,0x645732100a64f0a9a74520e26857464548252423221706050302010,0x90741253600664f0a743261500678654e07d846832e41d886421e419a0843180f868565746454423221706050302010,0x24653710072475361007423160750a123465700e75130e29daa16165710ea161d90987510f756554834232813121706050302010,0x76f0f91123465700e939963599975410e5a99630876420f756584544232814121706050302010,0x54326170079124753610070068120ed9867565544232816121706050302010,0x5a65820e01857565548252423221706050302010,0x76f04123465800e658432100c542163800a543182600a543261800a86db407d071254310e63450e12320854261f877654434232413121806050302010,0x76f05423160850a76f0d241563800b453180620a243561800b87a187530e02a187350e02a287150e310643170f877654534232513121806050302010,0x76f072485361007586432100d5482631004866461320e01877654634232613121806050302010,0x76f06423160850a658432100c88db1d01877654734232713121806050302010,0x7532614002915416832008546182300a07600c877664544232614121806050302010,0x542163800a87450e0232877674544232714121806050302010,0x76f0984326150065412836009456180320aa31924510e877665544232615121806050302010]
def Ἄ : ὘ ℕ := [0x76f08241563800b8a000d67510e877675544232715121806050302010,0x71260ee31072160ee310e4e3330876421f389810e0981082150e98330976421f289010e1901082150e90dc0986421f28e233e1e233e0e2dc0987421f28dd33e1dd33e0dddc0987521f098765310f827262524232218070605040302010,0x465237100c745263100c746235100c42f0c2862430e102862830e100662130e2a0432084f837262524232813121706050403010,0x673152400a423165800a523184600a873152400a08511d87150e511d87140e141d0865021f877673524232713121806050403010,0x8735461201287632541012875326140119478354612011939279354612012796325410129753261401187f127935461201187f119289354612012896325410129853261401187f129835461201187f1187f101b78240e93210e1b78940e93210e1b8078910e0952092f1be7da1be6da1b83240ee50a52082f1be7a41be6a41b52e50a52082f0a93073f989787544232614121605040302010,0x95958917354201087f109c001398540e1a3784670e00130583240e130598240e1a086543180f987664544232219080705040302010,0x9a999897969a999897968957312401287f11052039051aa5052038910e0a54082f987664544232918121705040302010,0x9d9c9b9d9c9b981735420119835471201105e948210e05e838210e05e832810e0542082f987664549282423221705040302010,0x9e31f159786f1c31f1597985731240119853271401184670e0049120eea1737ea48230e370a53081f987694846454423221705040302010,0xa09f31f169b98a09f31f169b988917354201289732541012273758910e273759810e59240e85230eeb59840e85230eeb85240e59830eeb0a54082f0a95251f987695856454423221705040302010,0x9f31f179c99959f31f179c99958975412301187f110076820e46910e0086720e46910e2786420e76910e0986120f89670e005c89670e0046820e0a73081f989686766454423221705040302010,0xa09e31f189d9aa086f1c31f189d9a9815473201298354712012009778910e0097e5e72179e621795279830e790a54082f0a97271f989787766454423221705040302010,0xa185f1f87260e001386270e0013ec97260e1aec96270e1aec42380874290f060a13650a1a087643180f985472624232219080706050302010,0x73f2063f2087645301221a3a273f2063f2097645301221a3a2280aed5d2b62810e5d2b330a32083f985472624232918121706050302010,0x71f218135472602181654723021a3a171f219135472602191654723021a385f1f5d9d2b98421e5b4098421e7c400987340f5d9d1389421e5b4089421e7c400a87340f6262150e49320ee49df0e462840ef00a53083f0a96041f989484547262423221706050302010,0x3681254701f3951264701f87460e110186470e1101811126a697460e67a696470e67a66682460e0876190ff197460e67f196470e67f16682460e0876390f087642280f987464544232219080706050302010,0x8657432102465f24a6a5a49657432102465f24a6a5a466a72695471ea72695461ea7f30a87310f162bf2162b500a52085f987464544232918121706050302010,0x8657432102565f25a79657432102565f25a79a74920e260458920e26d258920ef30a87584f987464549282423221706050302010,0x31f23a53681254701f31f23a53951264701ff4682684970e682684960e68f30987594ff464830e01f407950a42082f989484746454423221706050302010,0x86574321026a831f24a7a69657432102665f2631f24a7a68107a8162b5016d789510e1689520e500a53051f810759820e0a63081f989585746454423221706050302010,0x675843210136759432101387560e0013aa001398570e1a29a681570e2975421e81560ef665421e81570ef60a87510faaa90082570ea900d4f511a96775630ef51122096541162f087643180f987565544232219080706050302010,0x76f29ab3428160751aaaa976f29ab3429160751aaaa91a2256910e002b75810e002bd90a62086f987565544232918121706050302010,0x6458730121a7458630121aac6459730121a7459630121aac96542e0457120e96542e82370e57120e96572e67300943170fe975820e01e975620e010a63086f987565549282423221706050302010,0x813246570288132475602831f28aa67584321013913246570289132475602831f28aa675943210139329a55922a55a29a50876120f9329f75922f75a29f70876120f56940ea09b58940ea09b75640e2df00a65086f0a96041f987565948454423221706050302010,0x31254876013685943210133681254901f683125490135389462101f59432618013f885420eabf829a4f8acab0975275f2767820e94210e271294210e0a97520f877694544232219080605040302010]
def Ἃ : ὘ ℕ := [0x31254876013312546790133681254901f312548790130079120e0c004df90097120e0c79230e820c0482f997230e820c0a98420fa279320e0ca278320ef9a297320e0c0a98530f0a9864610f978776544232219080706050302010,0x86f2db0afaead76f14a9965843210229541263801976f209543261801996001269310e0adbed0a64ed0a84261f877654934232913121806050302010,0x86f2fb2b1ad76f15aa965843210239541263801d938546210219543261801a97ea0232fa0d3287450e02320975197f877694544232914121806050302010,0x86f31b4b3ae76f163429160851a76f249541263801e938456012219543261801b9831a884510e21a85021a867510e0976274f877695544232915121806050302010,0x75432816014b3b1af76f18ab9586432102495412836016938546210209700fb0c879676544232916121806050302010,0xb4b2b076f173429160851a965843210239541263801999000d15978776544232917121806050302010,0x46758321019468573210254875632101976f19ac76f259541263801c9384560121f9543261801c9b68fdab68fca46887520eab0976274f877695549252423221806050302010,0x713548260204875632101976f1b8459630121a95864321025954128360159543281601569230e1201879676549262423221806050302010,0x4685732102576f1aac9c2167920e01978776549272423221806050302010,0x7586432102631f2fb17695432101c9132485602895412836017918543260219543281601796754e070d46732efa0d76421efa210643170f879676946454423221806050302010,0x31f30b2312548760139541263801a9543261801a94780e310194780ead0194780e00150842092f978776947454423221806050302010,0x7132465802731f3148756321019b376f1e65f2695412836018918453062219543281601898765e00fb45932ea3fb95421ea369230e0943190f879676956554423221806050302010,0x31f3246857321025b476f1d9541263801b9384560121f9543261801b9f95780e000245732e830275421e83310a43170f978776957554423221806050302010,0x71324658027758643210267541263801471354826020754328160147695432101c913246580279586432102695412638014913548260209543281601486f1c001268910e0084960084d10a98261f988796867654423221806050302010,0xb55796432103378962e93250e2078952eb02078942eb0530765390f79862e93250e2068952e422068942e42530865390f79852eb02069852e422058942e42380875390f79842eb05369842e425359842e42380876390f79832e855369832e435359832e43380876490f087654180f987262524232219080706050403010,0x8465372103463f348736452103443f34b69465372103463f349736452103443f34b642382a93271e382a93261e282a93251e287d93281e87260e2a93281e86270e2a93281e85270e7d0876280f0a8763410f626952810eb26952810e65382a0932094f62691098721eb11098621e621098521e623379842e381069842e281059842e28330876190f0a8762480f0a32083f987262524232918121706050403010,0x8456732101f6498532101f8356492101f6458392101f846539210336358192401f3a022c63250e0d2c08022c0973173f6a7b9692140e67820e1092150e7b960a96421f6a7b0c92140e121092150e7b0c0a76421f440242510e92360e0d42510e92780e0242510e0973173f44022a92360e0d2a92780e022a0973173f0a9765310f877692524232219080605040302010,0x8456732101f6459732101f846539210338459732101f97852e76240e1a97842e861a97832e86200654180f87952e76240e6b87942e866b87932e86340654190f97650e52c997250e9cc997250e6442610e0654162f0a98620f978776524232219080706050403010,0x5246738102eb75248736102e8764235102b42f2b945673210209431265802695312846026945126380259458632103494532618025945873210206a87930e3d6a643d93250e510c0842096f877693524232913121806050403010,0x743528160223248756102e5238746102e5248736102e945763012219431285602493512846024945128360249458362103463250e340c6c340c1861250e3d0732093f879676524232916121806050403010,0x53f3543f35b7945673210219431265802593512846025945126380259458732102153240e0d1552340e0d1591780e453d75231e521574231e08150a65270f0652032f978776524232917121806050403010,0x713548260349457630121f914328560239135284602391452836023943528160236c76240e1a68732e6c2068752e96732e2068742e96732e530765370f67852e69240e1a67842e6c1a67832e6c20087654180f879676926252423221806050403010,0x8456732101f836d390867940e3908ad2c0654192f978776927252423221806050403010,0x71432658022713528460227145263802271354826034743528160229457630121f91432658022913528460229145263802291354826034943528160229457830121f2468930e122469830e122494840a98263f2368930e122369830e122394840a98263f68940e141269840e141268740e14840a98264f0654021f988796867652423221806050403010,0x3217865403165478321031321459670316593241702e654129370319236574102e54f31987126340316239847102eb33063988765745432714121907060403010]
def Ἂ : ὘ ℕ := [0x3217865402f6547832102f53241967019265149370193219865402f6549832102f54f329871263403243f350b1c17a91c178778140e090973051f988765845432814121907060403010,0x65478321030246159370256549832103054f3027918634025b20b04820b274d0b46820964021f988785655432815121907060403010,0xb0403988785655482523221907060403010,0xbfbebdbc31f38bbbab9bfbebdbc31f38bbbab998f3dbebd98f3a31f3898f39ba98f37a8917354203687f3605e8540589a40e5405a1240e89a30e0a540a2f058a240e6b05b46b05348a930e0b54092f058a240e1105b4110598240e8a930e0b54092f0ba3081fa9a898766454423221705040302010,0x89165432703f98135472603f897645301240c298165472303f98764530123ec1c08a165432703fa8135472603f8a7645301240c2a8165472303fa8764530123ec1c071f3fa9135472603f9a764530124098f40a9165472303f9a764530123ec198f3ea3270e0a3ba1270e0af6a3270e0a130a420a8f060a3bb20a3b0b93093f91270e0a8a320e91270e0a8a920e8a270e0a91320e9a270e0aa79a270e0a8a320e0a942a1f0b32093f650a8a320e060ab5b20ab50b93093f0ba3081fa9a898547262423221706050302010,0x89657432104565f45c7c631f42c5c4c38a657432104565f45c7c631f42c5c4c3a9657432104565f45c798f4431f4298f43c498f41a5470e072ba5470e072b8107a9120ea9470e072b0b95195fa5470e0789a20e0a630a1f6607b66607b681073b9a470e07b60a951a5f66078a920e0b63091f98470e07b6163bf216d79a810e16b5f20b53081f98470e078a920e0b93091f0ba5085fa9a898746454423221706050302010,0x891324657047981324756047891324657048cb31f47cac9c88a1324657047a813247560478a1324657048cb31f47cac9c8a91324657047a913247560479a132465704898f4931f4798f48c998f46a6570e003b98650e5422a6570e00130a720a8faa003b89570e003b0b96096f8a650e6b228a950e6b2291650e8a230e22f59a230e229a650e8a230e220a972a1f0b62096f8a650e1122aa00b58a950e11220b96096f0ba3081fa9a898756554423221706050302010,0xcdcccd18763254a04a9a675432103798f469a65843210419a54126380379a385462103e9a543261803798f37a9670e0013a9870e0096120ea9870e0096720e0973071f18a9230e0118a9530e011800a9510e0a42052f18a9320e0118a9230e011800a9120e096432690fa9877654423221a090806050302010,0x86f4fd2d1d0cfce86f4fd2d1d0cfce76f38c9a96584321042a9541263803ba9385462103f9a5432618039ba000d67a10e000289a10e000d69a10e0b97197fa98776544232a19121806050302010,0x86f52d5d4d386f52d5d4d39a675432103998f489a65843210439a541263803a9a384560123e9a543261803a98f392167a20e013189a20e012169a20e010b97297fa9877654a292423221806050302010,0x86f54d7d631f4dcfcc86f54d7d631f4dcf18763254a04a76f3acba965843210449a541263803ca938546210409a543261803cbc87940e0002b400026a940e000d0a971a7fb7000289a40e000269a40e000d0b97197fb72d7089a40e2d7069a40e2dac0b97497f0ba6041fa98776a49454423221806050302010,0x86f56d9d831f4ed3d086f56d9d831f4ed3d076f3b9a132465804876f459a541263803d9a38456012409a543261803dbd31fd59a10e21fc59a10e21b859a10e0976274f31fd5a910e21fc5a910e21b85a910e0976274fb9b83289a50eb83269a50e87520e320b97597f0ba5251fa98776a59554423221806050302010,0xdad8d631f4fd4d197f58d8d631f4fd4d19a675432103da91324856047a95864321045a95412836038a9185432603fa9543281603898f3a001269a10e00126a910e87a60e0026910e89a60e0026910e00126a910e0b97197f0ba8261fa987a6967654423221806050302010,0xd9d731f50d5d2cdd9d731f50d5d2cd76f3c9a13246580489a65843210449a54126380399a384560123e9a5432618039be47000297a80e000297a60e000d0a971a7f470002470067920e0b83091fa9a797877654423221806050302010,0x89165432705a98135742605a98136742505a89165732405a98165742305a20f59dcdb8a165432705aa8135742605aa8136742505a8a165732405aa8165742305a20f59dcdb71f5aa9135742605aa9136742505aa9165732405aa9165742305a9a7654301259dc98f595506487443a1260e74a9721e8574a9621e430b87490fa4721e4448a9721e4448bb445b0b86294fa4621e44baa9621e44babb447c0b76294f06483b0a9873540f78942e35bc78962e553a78952e55350b76490f68942e06bc79862e553a68952e55060b86490f58942e06a1260e79852e553569852e55060b87490f59842e06a1260e79842ebb3569842ebb060b87590f0a8765380f3c064874a4270e69749a721ea4260e749a621ea4270e0a874a0f94721e73489a721e734872735b0a862a4f94621e73ba9a621e73ba72737c0a762a4f0648a9120e0b9873540f78a42e356a78a62e3c3a78a52e3c350a764a0f68a42e066a7a862e3c3a68a52e3c060a864a0f58a42e06697a852e3c356a852e3c060a874a0f5a842e06697a842e72356a842e72060a875a0f0b8765380f65b18878a32e98260e7168a32e657158a32e65b198a32e97260e7198a32e96270e7198a32e95270eb10876290f0b8763480fa8270e853a89a52e433589a72e5a832e8589a62e5a832e4309875a0f8a972e853a8a962e433a8a952e43350b9876490fb2a8260e94250ea9270e98260e718a270ea9260e98250e0a930a4f0b93093f0ba3081fa9a898726252423221706050403010,0xdeddde93f5b9a456732103e9a14326580419a13528460419a14526380419a45836210599a43526180419a458732103ea9876e883472bda3240e3cbd8807653a0f9a876e88347218a3240e3c188809653a0fa9780e6d95230ea9180e6d95230ea9160e5295230e0a97271fa9780e4594230ea9180e4594230ea9160e0894230e0a97271fa9780e4580a9180e4580a9160e08800a97271f097654190fa9877652423221a090806050403010,0x86f5ee1e053f5d43f5ddf86f5ee1e053f5d43f5ddfa9456732103fa94312658045a93512846045a94512638045a9458362105a9a4352618043a9458732103f083467a10e453483a10e083463a10e0b97273f18bc2c47bc2ca9250e340c0a820a6f89083d89a33d899c1064250e9a130e0c89641089642a0732043fa8761e9a250e3da5231e9a240e0ca4231e9a250e0c09652a0f086541162f0b32093fa98776524232a19121806050403010,0x86f60e3e2dd86f60e3e293f5b9a457630123e9a14326580449a13528460449a14526380449a45836012599a43526180449a457830123e836d398a950e6d396a950e52390a972a7f0867940e3945b439086a940e390a972a7f08ad2c458a930e2c086a930e2c0a972a7f0654192fa98776a29252423221806050403010,0xe498763142505e41f5e98765142305ee2e097f62a8763142505e41f5ea8765142305ee2e09a4576301240a91432856042a91352846042a91452836042a9158432605aa943528160429a457830123e186a250e51186a150e51186a140e140b65321fa9876e73250e61240e67521e89a60ed6cc89a60e73250e0965370f9a680e86519a680e76150e519a680e76140e140765321f9a670e85240e199a670e71199a670e3a61240e0a7654780fa6780e6c8018a9250e63240ea6780e9a250e69240e0a730a3f0b73091fa987a6967652423221806050403010,0x98763142505f41f5f98765142305fe3e1dea8763142505f41f5fa8765142305fe3e1de9a45673210409a14326580439a13528460439a14526380439a45836012599a43526180439a45873210400842a30e15b942a30e15b752a30e1508653a2f0867a30e2cb96d3a910e0867a40e3a910e0a653a2f8367a30e2c5259a30e1559a40e87a30e150a853a2f87940e67a30e52910e0849a30e155a940e87a30e150a863a2fb7ad52910e084a930e15b94a930e150a864a2f0b8654192fa9a797877652423221806050403010,0x76549832104a49876532104a132a7865404b132a4596704b132a6495705c132a6594704b765493a2104a365497a2105ba6543291704a132a9865404b498763a2104a93f5ba9873261404a9a560e04037a560e11030b04030a862a8fa9870e0945910ea2870e0945910ea2560e78930e45910e0b94192fa7890e0945710e8a0945710ea2560e98730e45710e0b94172fa2870e93560e038a73560e038a56030a86283fa2870e91560e278a71560e278a56270a86281f0ba842250f98876554a23221a090706040302010,0x26547839104c26549738105d26549837104c29874536104c29876435105d29876534104ca32178654058a6547832104ca32145967058a32164957062a32165947058a65412937051a6549732105da65432917051a32198654058a6549832104c54f4ca98712634051dfa98732614051ce0998720e7a310e72560e758b72560e98730e8b0b94271f8c3a120e78310e413a120e98310e0b3a120e78310e0a86384f8c468b41758b0b468b0a86184f0642042f98876554a332a13121907060403010,0x654789321063e6e559873261404c29876534104ca3217865404fa6547832104fa32145967056a3216795405ea32165947052a65412937056a6549732105ea65432917052a3219865404fa6549832104f54f4ea9871263404e43f5d98a40e5463b35463a4560e178d09520a7f988765a45432a14121907060403010,0x654789321064e765498732106429876435105da32178654052a65478321050a32145967054a32164957060a32165947054a65412937057a6549732105fa65432917053a32198654052a6549832105054f4da98712634051cf41548d7a560e548da7890e306308620a4f0b3045a10ebd3045a10eb33065a10e78921e0065a10ea5621e008da5421e098d0a76420f0b9751175f9887a5655432a15121907060403010,0x654321789065e865432198706549876532104aa32178654053a65478321053a32145967055a32164957061a32165947055a65412937055a65497321061a65432917055a32198654053a654983210539a560e04037a560e11030b04030a862a8f9887a56554a2523221907060403010]
def Ἁ : ὘ ℕ := [0x86f70f3f2f1a9f6e31f6cefeeed86f70f3a9f70a9f6fa9f6e31f6cefa9f6ced86f70f3f2f1a9f6e31f6cefeeeda9b6754321067a9b865432106aa9b6584321069a9b5412638067a9b3854621068a9b5432618067a9b8754321067470002c20002c1000d0b971b7f4b00024a000236000d0c971a7f4b00493600c04a00490ca96a7f0cb3091fbab9a9877654423221806050302010,0x86f76f9f8a98763142507441f74a987651423074f7f6f586f76f9a9f769b8763142507441f74b987651423074f7a9f74f586f76f9f8ba8763142507441f74ba87651423074f7f6f5a9b4567321068a9b1432658069a9b1352846069a9b1452638069a9b4583621072a9b4352618069a9b458732106847241dc2241dc124c30b973b7f4b241d4a241d3624c30c973a7f4b24493624c04a24490ca96a7f0cb3093f47231dc2231dc123c30b973b7f4b231d4a231d3623c30c973a7f4b23493623c04a23490ca96a7f0cb3093f471470c21470c114ac0b974b7f4b14704a14703614ac0c974a7f4b14493614c04a14490ca96a7f0cb3094f0654021fbab9a9877652423221806050403010,0xa654321987078a987321654078fa9654321b87078b987321654078a3f78ba3217865406bba6547832106bba3214596706bba32164957073ba3216594706bba6541293706bba65497321073ba6543291706bba3219865406bba6549832106b54f6bba9871263406bf5ba9873261406bed9b560e04037b560e11030b04030a862b8f98a60e0403360403c511030ba82b8f98a40e044c9ba40e044c7ba40e114c0ba82b8f0c752a5f56250378960e250378940e254c0975295f0b2503bd2503b3254c0975275f96540e25c476540e2598210e98540e25c40a86286f8c25c4412598210e0b25c40a86284f0ca875a20fba988765543221b0a0907060403010,0xa65478932107aa65498732107ba65498732107a64f7afdfcfbb65478932107ab65498732107bb65498732107a64f7afdfcfbba32178654070ba6547832106cba32145967070ba32164957076ba32165947070ba6541293706fba65497321074ba6543291706dba32198654070ba6549832106c54f6cba9871263406ff6ba9873261406dee091378b10e094d9ab10e09137ab10e0ca81a8f65430e1378b10e65430e4d9ab10e65430e137ab10e0ca81a8f8c462ba10e41752ba10e0b462ba10e0a86184f8c462ab10e41752ab10e0b462ab10e0a86184f752978b10e46299ab10e75297ab10e0ca81a8f0cb5321f0642042fba9887655432b1a121907060403010,0xa65432178907ba65498732107ca65432198707ba98732145607bfea98732165407bfab65432178907bb65498732107cb65432198707bb98732145607bfeb98732165407ba3f78ba32178654071ba6547832106dba32145967071ba32164957077ba32165947071ab6541293706eba65497321075ab6543291706eba32198654071ba6549832106d54f6dab9871263406ef7ab9873261406eef9b560e04037b560e11030b04030a862b8f98a60e0403360403c511030ba82b8f98a40e044c9ba40e044c7ba40e114c0ba82b8f0c752a5fba98876554b2a23221907060403010,0xba654321789080ba654321987081ba654321987080ba987321456080ba987321654081ba98732165408031f80ba987654321081ba987654321080ba98765432107fca654321789080ca654321987081ca654321987080ac987321456080ca987321654081ca98732165408031f80ca987654321081baf80ca98765432107fbc654321789080cb654321987081cb654321987080bc987321456080cb987321654081bc98732165408031f80cb987654321081baf80cb98765432107fcba3217865407dcba6547832107dcba3214596707dcba3216495707ecba3216594707dcba6541293707dcba6549732107ecba6543291707dcba3219865407dcba6549832107d54f7dcba9871263407dcba9876432107ecba9873261407dffab890e1c19abc90e1c19abc70e87190ca84c8f781c19761c197787190da84b8f78c6197798a50e1976c6190dba7b8f0dc60a4fab890e5617abc90e5617abc70e0b170ca85c8f785617765617770b170da85b8f78c5177798a60e1776c5170dba7b8f0dc70a5fab890e1c09abc90e1c09abc70e87090ca84c8f781c09761c097787090da84b8f78c6097798a50e0976c6090dba7b8f0dc60a4f0753051fcbcaba988765543221907060403010]
def ώ := Ἆ ++ Ἅ ++ Ἄ ++ Ἃ ++ Ἂ ++ Ἁ
def ἆ := Ϗ.map (ê 10)
def ò := ώ.map (ê 15)
lemma ἞ : (Ϗ.zipIdx 0).all (ö 2 10 ἆ) = true := by decide +kernel
lemma Ἕ : (Ἆ.zipIdx 0).all (ö 3 15 ò) = true := by decide +kernel
lemma Ἔ : (Ἅ.zipIdx 25).all (ö 3 15 ò) = true := by decide +kernel
lemma Ἓ : (Ἄ.zipIdx 50).all (ö 3 15 ò) = true := by decide +kernel
lemma Ἒ : (Ἃ.zipIdx 75).all (ö 3 15 ò) = true := by decide +kernel
lemma Ἑ : (Ἂ.zipIdx 100).all (ö 3 15 ò) = true := by decide +kernel
lemma Ἐ : (Ἁ.zipIdx 125).all (ö 3 15 ò) = true := by decide +kernel
lemma ĺ : Ĝ := by
  obtain ⟨B, M⟩ := Ķ Ϗ ἞
  apply ĩ B
  intro ps z j Ἷ E N
  obtain ⟨p,_,rfl,J,j⟩ := ί.mp j
  obtain ⟨q,_,rfl,P,j⟩ := ί.mp j
  obtain ⟨r,rfl,H⟩ := List.map_eq_singleton_iff.mp j
  have simple := Ŧ _ Ἷ N
  have K : z ∈ q.἟ ∧ (z ∈ p.἟ ∨ z ∈ r.἟) := by simp [ľ] at E; tauto
  obtain ⟨d,e,eq⟩ := Ἇ q z K.1 P
  rcases K.2 with C|C
  · obtain ⟨a,b,c,G⟩ := Ϧ p z C J
    obtain ⟨x,y,F⟩ := Ἇ r r.first (by simp [Ù.἟]) H
    let f (i : Þ) := [z,a,b,c,d,e,r.first,x,y][i.val]?.getD z
    apply Φ (M 12 (by decide)) f simple
    have A : Ò (ê 10 (Ϗ[12]'(by decide))) =
        À (0:Þ) [1,2,3] 0 + (À 0 [4,5] 0 + À 6 [7,8] 6) := by decide +kernel
    rw [A]; change _ = p.edges + (q.edges + (r.edges + 0))
    rw [G,eq,F,add_zero]; simp only [ç,ᾄ,ä]; rfl
  · obtain ⟨g,h,F⟩ := Ἇ r z C H
    obtain ⟨a,b,c,G⟩ := Ϧ p p.first (by simp [Ù.἟]) J
    let f (i : Þ) := [z,d,e,g,h,p.first,a,b,c][i.val]?.getD z
    apply Φ (M 11 (by decide)) f simple
    have A : Ò (ê 10 (Ϗ[11]'(by decide))) =
        À (5:Þ) [6,7,8] 5 + (À 0 [1,2] 0 + À 0 [3,4] 0) := by decide +kernel
    rw [A]; change _ = p.edges + (q.edges + (r.edges + 0))
    rw [G,eq,F,add_zero]; simp only [ç,ᾄ,ä]; rfl
lemma į : Ċ := by
  have F : (ώ.zipIdx 0).all (ö 3 15 ò) = true := by
    simp only [ώ, List.zipIdx_append, List.all_append, List.length_append]
    change ((((((Ἆ.zipIdx 0).all (ö 3 15 ò) && (Ἅ.zipIdx 25).all (ö 3 15 ò)) &&
      (Ἄ.zipIdx 50).all (ö 3 15 ò)) && (Ἃ.zipIdx 75).all (ö 3 15 ò)) &&
      (Ἂ.zipIdx 100).all (ö 3 15 ò)) && (Ἁ.zipIdx 125).all (ö 3 15 ò)) = true
    rw [Ἕ, Ἔ, Ἓ, Ἒ, Ἑ, Ἐ]; rfl
  obtain ⟨B, P⟩ := Ķ ώ F
  apply ĩ B
  intro ps z A Ἷ C H
  obtain ⟨p,_,rfl,N,A⟩ := ί.mp A
  obtain ⟨q,_,rfl,M,A⟩ := ί.mp A
  obtain ⟨r,_,rfl,K,A⟩ := ί.mp A
  obtain ⟨s,rfl,J⟩ := List.map_eq_singleton_iff.mp A
  have G : z ∈ p.἟ ∧ z ∈ q.἟ ∧ z ∈ r.἟ := by
    simp [ľ] at C
    rcases C with ⟨a,b,c,_⟩|⟨a,b,c,_⟩ <;> exact ⟨a,b,c⟩
  obtain ⟨a,b,c,S⟩ := Ϧ p z G.1 N
  obtain ⟨d,e,f,eq⟩ := Ϧ q z G.2.1 M
  obtain ⟨g,h,i,R⟩ := Ϧ r z G.2.2 K
  obtain ⟨x,y,Q⟩ := Ἇ s s.first (by simp [Ù.἟]) J
  let φ (j : Þ) := [z,a,b,c,d,e,f,g,h,i,s.first,x,y][j.val]?.getD z
  apply Φ (P 130 (by decide +kernel)) φ (Ŧ _ Ἷ H)
  have E : Ò (ê 15 (ώ[130]'(by decide +kernel))) =
      À (0:Þ) [1,2,3] 0 + (À 0 [4,5,6] 0 +
      (À 0 [7,8,9] 0 + À 10 [11,12] 10)) := by decide +kernel
  rw [E]; change _ = p.edges + (q.edges + (r.edges + (s.edges + 0)))
  rw [S,eq,R,Q,add_zero]; simp only [ç,ᾄ,ä]; rfl
abbrev Ģ : ὖ (Ὑ (ᾋ 6)) :=
  À 2 [0] 3 + À 4 [0,1] 5
lemma Ŭ {n : ℕ} (f : ᾋ 6 ↪ ᾋ n) (A B : ὘ (ᾋ n))
    (J : (f 2 :: f 0 :: f 3 :: A).Nodup) (q : f 1 ∉ A)
    (E : (f 4 :: f 0 :: f 1 :: f 5 :: B).Nodup)
    (P : Ë (ᾋ n))
    (full : Â P + (Ģ.map (Sym2.map f) +
      (À (f 3) A (f 2) + À (f 5) B (f 4))) ∈ Æ (ᾋ n)) :
    (∃ C : Ë (ᾋ n), Â C ∈ Æ (ᾋ n) ∧
      C.map ὡ = (A.length+4) ::ₘ (B.length+3) ::ₘ P.map ὡ) ∨
    (∃ Q : Ë (ᾋ n), Q.map ὡ = P.map ὡ ∧
      Â Q + ((À (2 : ᾋ 6) [1] 3 + À 4 [0,1] 5).map (Sym2.map f) +
        (À (f 3) A (f 2) + À (f 5) B (f 4))) ∈ Æ (ᾋ n)) := by
  have W : f 0 ∉ A := λ h => (὾.mp (὾.mp J).2).1 (by simp [h])
  have V : f 0 ∉ B := λ h => (὾.mp (὾.mp E).2).1 (by simp [h])
  have hb' : f 1 ∉ B := λ h => (὾.mp (὾.mp (὾.mp E).2).2).1 (by simp [h])
  have ext (i : ᾋ 6) (h₁ : i ≠ 0) (h₂ : i ≠ 1) : Å (f 0) (f 1) (f i) :=
    ⟨λ e => h₁ (f.injective e),λ e => h₂ (f.injective e)⟩
  obtain ⟨a₀,a₁⟩ := ÿ A (ext 3 (by decide) (by decide))
    (ext 2 (by decide) (by decide)) (λ t G => ⟨λ e => W (e ▸ G),λ e => q (e ▸ G)⟩)
  obtain ⟨b₀,b₁⟩ := ÿ B (ext 5 (by decide) (by decide))
    (ext 4 (by decide) (by decide)) (λ t G => ⟨λ e => V (e ▸ G),λ e => hb' (e ▸ G)⟩)
  obtain ⟨z,M,T,Q,K,H⟩ := ď f 0 1 2 (by decide) Ģ (by decide) _
    (λ t => by rw [è,a₀,b₀,zero_add])
    (λ S => by rw [ᾄ,a₁,b₁]) P full
  have k : ∀ i : ᾋ 6, i ≠ 2 → Ã 0 1 i Ģ = 1 → i=3 ∨ i=4 ∨ i=5 := by decide
  rcases k z M T with h|h
  · subst z
    right
    exact ⟨Q,K,(show Ģ.map (Û 0 1 2 3) = À 2 [1] 3 + À 4 [0,1] 5 by decide) ▸ H⟩
  · left
    obtain ⟨s,R,U⟩ : ∃ s : ᾋ 6, (s=0 ∨ s=1) ∧ Ģ.map (Û 0 1 2 z) =
        À 2 [1,0] 3 + À 4 [s] 5 := by
      rcases h with rfl|rfl
      · exact ⟨1,Or.inr rfl,by decide⟩
      · exact ⟨0,Or.inl rfl,by decide⟩
    have n₁ : (f 2 :: f 1 :: f 0 :: f 3 :: A).Nodup := by
      simp_all [List.nodup_cons]
    have n₂ : (f 4 :: f s :: f 5 :: B).Nodup := by
      rcases R with rfl|rfl <;> simp_all [List.nodup_cons]
    obtain ⟨C,Y,ᾌ⟩ := ã (f 2) (f 1 :: f 0 :: f 3 :: A) n₁ (by simp)
    obtain ⟨D,X,Z⟩ := ã (f 4) (f s :: f 5 :: B) n₂ (by simp)
    refine ⟨C ::ₘ D ::ₘ Q,?_,?_⟩
    · rw [U,ᾄ,ä,ä] at H
      simp only [Â,cons_bind] at H ⊢
      rw [ᾌ,Z,show À (f 2) (f 1 :: f 0 :: f 3 :: A) (f 2) =
        À (f 2) [f 1,f 0] (f 3) + À (f 3) A (f 2) from á (f 2) (f 3) (f 2) [f 1,f 0] A,
        show À (f 4) (f s :: f 5 :: B) (f 4) =
        À (f 4) [f s] (f 5) + À (f 5) B (f 4) from á (f 4) (f 5) (f 4) [f s] B]
      simp only [ᾉ,List.map_nil] at H
      convert H using 1
      abel
    · simp [Y,X,K]
lemma κ {n : ℕ} (p u q b v w : ᾋ n) (A B : ὘ (ᾋ n))
    (V : (p :: u :: q :: A).Nodup) (U : (b :: u :: v :: w :: B).Nodup)
    (M : v ∉ p :: u :: q :: A) (P : Ë (ᾋ n))
    (full : Â P + (À p (u :: q :: A) p + À b (u :: v :: w :: B) b) ∈ Æ (ᾋ n)) :
    (∃ C : Ë (ᾋ n), Â C ∈ Æ (ᾋ n) ∧ C.map ὡ =
      (A.length + 4) ::ₘ (B.length + 3) ::ₘ P.map ὡ) ∨
    (∃ Q : Ë (ᾋ n), Q.map ὡ = P.map ὡ ∧
      Â Q + (À p (v :: q :: A) p + À b (u :: v :: w :: B) b) ∈ Æ (ᾋ n)) := by
  have ndB' : (b :: u :: w :: B).Nodup := by simp_all [List.nodup_cons]
  have E (T : ὘ (ᾋ n)) (Y : (p :: T).Nodup) (X : T.length = A.length + 3)
      (edges : À p T p + À b (u :: w :: B) b =
        À p (u :: q :: A) p + À b (u :: v :: w :: B) b) :
      ∃ C : Ë (ᾋ n), Â C ∈ Æ (ᾋ n) ∧ C.map ὡ =
        (A.length + 4) ::ₘ (B.length + 3) ::ₘ P.map ὡ := by
    obtain ⟨C,ᾌ,ᾏ⟩ := ã p T Y (by omega)
    obtain ⟨D,Z,ᾎ⟩ := ã b (u :: w :: B) ndB' (by simp)
    refine ⟨C ::ₘ D ::ₘ P,?_,by simp [ᾌ,Z,X]⟩
    simp only [Â,cons_bind]
    rw [ᾏ,ᾎ]
    convert full using 1
    rw [←edges]
    abel
  by_cases wp : w = p
  · subst w
    left
    apply E (v :: u :: q :: A) (by simp_all [List.nodup_cons]; grind) (by simp)
    simp only [À,← ᾅ]
    rw [show s(p,v) = s(v,p) from Ὣ,show s(v,u) = s(u,v) from Ὣ,
      show s(p,u) = s(u,p) from Ὣ]
    abel
  by_cases wq : w = q
  · subst w
    left
    apply E (u :: v :: q :: A) (by simp_all [List.nodup_cons]; grind) (by simp)
    simp only [À,← ᾅ]
    abel
  have k (t) (ᾍ : t = p ∨ t = q) : b ≠ t := by
    intro eq
    have R := Ὧ.mp (Ὗ (ᾋ n)).edgeFinset.nodup s(b,u)
    change (é _).count s(b,u) ≤ 1 at R
    have W := le_iff_count.mp (Ġ full) s(b,u)
    rw [count_add,count_add] at W
    have h₁ : s(b,u) ∈ À p (u :: q :: A) p := by
      rcases ᾍ with rfl|rfl <;> simp [eq,À,Ὣ]
    have h₂ : s(b,u) ∈ À b (u :: v :: w :: B) b := by simp [À]
    have := count_pos.mpr h₁
    have := count_pos.mpr h₂
    omega
  have H : [u,v,p,q,b,w].Nodup := by
    have := k p (Or.inl rfl)
    have := k q (Or.inr rfl)
    simp [List.nodup_cons] at *; grind
  let f : ᾋ 6 ↪ ᾋ n := ⟨[u,v,p,q,b,w].get,H.injective_get⟩
  have J (t) : À p (t :: q :: A) p = À p [t] q + À q A p :=
    á p q p [t] A
  have G : À b (u :: v :: w :: B) b = À b [u,v] w + À w B b :=
    á b w b [u,v] B
  rw [J,G] at full
  have K : Â P + ((À (2 : ᾋ 6) [0] 3 + À 4 [0,1] 5).map (Sym2.map f) +
      (À (f 3) A (f 2) + À (f 5) B (f 4))) ∈ Æ (ᾋ n) := by
    rw [ᾄ,ä,ä]
    change Â P + ((À p [u] q + À b [u,v] w) + (À q A p + À w B b)) ∈ Æ _
    convert full using 1; abel
  obtain done|⟨Q,lQ,hQ⟩ := Ŭ f A B V (by simpa [f] using
    (show v ∉ A from λ h => M (by simp [h]))) U P K
  · exact Or.inl done
  · refine Or.inr ⟨Q,lQ,?_⟩
    rw [ᾄ,ä,ä] at hQ
    change Â Q + ((À p [v] q + À b [u,v] w) + (À q A p + À w B b)) ∈ Æ _ at hQ
    rw [J,G]
    convert hQ using 1; abel
lemma Ĥ {s : ℕ} (R : ὖ (ᾋ s) → Prop)
    (C : ∀ (i j : ᾋ s) X, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      R (i ::ₘ X) → R (j ::ₘ X))
    (X Y : ὖ (ᾋ s)) (Q : X.card = Y.card) (H : R X) : R Y := by
  have A (i j : ᾋ s) (Z) (M : i.val ≤ j.val) :
      R (i ::ₘ Z) ↔ R (j ::ₘ Z) := by
    obtain ⟨k,N⟩ := j
    induction k with
    | zero =>
      have eq : i = ⟨0,N⟩ := Fin.ext (by simpa using M)
      rw [eq]
    | succ k L =>
      by_cases e : i = ⟨k+1,N⟩
      · rw [e]
      · have ne : i.val ≠ k+1 := λ h => e (Fin.ext h)
        have J : k < s := by omega
        have lt : i.val ≤ k := by change i.val ≤ k+1 at M; omega
        exact (L J lt).trans ⟨C ⟨k,J⟩ _ _ (.inl rfl),C _ ⟨k,J⟩ _ (.inr rfl)⟩
  have G (i j : ᾋ s) (Z) : R (i ::ₘ Z) → R (j ::ₘ Z) := by
    rcases le_total i.val j.val with h|h
    · exact (A i j Z h).mp
    · exact (A j i Z h).mpr
  have B (U W K : ὖ (ᾋ s)) (D : U.card = W.card) :
      R (U + K) → R (W + K) := by
    induction U using ὰ generalizing W K with
    | empty =>
      have eq : W = 0 := card_eq_zero.mp (by simpa using D.symm)
      simp [eq]
    | cons i U L =>
      obtain ⟨j,S⟩ := card_pos_iff_exists_mem.mp (show 0 < W.card by simp at D; omega)
      obtain ⟨W,rfl⟩ := exists_cons_of_mem S
      intro h
      have h' := G i j (U + K) (by simpa using h)
      have E := L W (j ::ₘ K) (by simpa using D) (by simpa using h')
      simpa using E
  exact add_zero Y ▸ B X Y 0 Q (by simpa using H)
lemma ĕ {s : ℕ} (G : Prop) (R : ὖ (ᾋ s) → Prop)
    (x : ὗ (ᾋ s)) (D J : ᾋ s) (N : D ∈ x) (Q : J ∉ x)
    (X : ὖ (ᾋ s)) (base q : ℕ)
    (lo : base ≤ q) (hi : q ≤ base + X.card) (E : R X)
    (ὕ : ∀ (i j : ᾋ s) Z, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      R (i ::ₘ Z) → G ∨ R (j ::ₘ Z))
    (A : ∀ Z, R Z → base + (Z.filter (· ∈ x)).card = q → G) : G := by
  by_contra h
  let H := q - base
  let Y := replicate H D + replicate (X.card - H) J
  have le : H ≤ X.card := by dsimp [H]; omega
  have L : X.card = Y.card := by simp [Y]; omega
  apply h
  apply A Y (Ĥ R
    (λ i j Z adj M => (ὕ i j Z adj M).resolve_left h) X Y L E)
  have C (k : ℕ) : ((replicate k D).filter (· ∈ x)).card = k := by
    induction k with
    | zero => simp
    | succ k K => simp [replicate_succ,N,K]
  have B (k : ℕ) : ((replicate k J).filter (· ∈ x)).card = 0 := by
    induction k with
    | zero => simp
    | succ k K => simp [replicate_succ,Q,K]
  simp [Y,C,B,H]
  omega
section
open Matrix
variable {V R : Type*} [὜ V] [Ὕ V] [CommRing R] [IsDomain R]
def ï (i : V) (x : ὚ V) : R := if some i = x then 1 else 0
omit [IsDomain R] in
lemma ρ (f : V → R) (x : ὚ V) :
    ∑ i, f i * ï i x = x.elim 0 f := by
  cases x with
  | none => simp [ï]
  | some x => simp [ï,mul_ite]
def Ę (w : ὚ V → R) (x y : V ⊕ V → ὚ V) :
    Matrix (V ⊕ V) (V ⊕ V) R :=
  λ ὆ e => match ὆ with
    | .inl i => ï i (x e) - ï i (y e)
    | .inr i => ï i (x e) * w (y e) - ï i (y e) * w (x e)
lemma ū (w : ὚ V → R) (x y : V ⊕ V → ὚ V)
    (j : ∃ i, w (some i) ≠ w none) : (Ę w x y).det = 0 := by
  let a (i : V) := w none * (w none - w (some i))
  let b (i : V) := w (some i) - w none
  let k : V ⊕ V → R := ὦ a b
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨k,?_,?_⟩
  · obtain ⟨i,A⟩ := j
    intro eq
    exact A (sub_eq_zero.mp (congrFun eq (Sum.inr i)))
  · funext e
    change ∑ i, k i * Ę w x y i e = 0
    rw [Fintype.sum_sum_type]
    change (∑ i, a i * (ï i (x e) - ï i (y e))) +
      (∑ i, b i * (ï i (x e) * w (y e) - ï i (y e) * w (x e))) = 0
    simp only [mul_sub,Finset.sum_sub_distrib,←mul_assoc,←Finset.sum_mul,ρ]
    cases hx : x e <;> cases hy : y e <;> simp [a,b] <;> ring
def Î (x y : V ⊕ V → ὚ V) (S : ὗ (V ⊕ V)) :
    Matrix (V ⊕ V) (V ⊕ V) R := λ e ὆ =>
  match ὆ with
  | .inl i => if e ∈ S then 0 else ï i (x e) - ï i (y e)
  | .inr i => if e ∈ S then ï i (x e) - ï i (y e) else 0
omit [Ὕ V] [IsDomain R] in
lemma Š {K : Type*} [CommRing K] (f : R →+* K)
    (x y : V ⊕ V → ὚ V) (S : ὗ (V ⊕ V)) :
    (Î x y S : Matrix _ _ R).map f = Î x y S := by
  ext e ὆
  cases ὆ with
  | inl i =>
    by_cases h : e ∈ S <;> by_cases l : some i = x e <;> by_cases r : some i = y e <;>
      simp [Matrix.map_apply,Î,ï,h,l,r]
  | inr i =>
    by_cases h : e ∈ S <;> by_cases l : some i = x e <;> by_cases r : some i = y e <;>
      simp [Matrix.map_apply,Î,ï,h,l,r]
omit [IsDomain R] in
lemma ô (x y : V ⊕ V → ὚ V) (S : ὗ (V ⊕ V))
    (f : V ⊕ V → R) (e : V ⊕ V) :
    (Î x y S).mulVec f e = if e ∈ S then
      (x e).elim 0 (f ∘ Sum.inr) - (y e).elim 0 (f ∘ Sum.inr) else
      (x e).elim 0 (f ∘ Sum.inl) - (y e).elim 0 (f ∘ Sum.inl) := by
  change (∑ i, Î x y S e i * f i) = _
  rw [Fintype.sum_sum_type]
  by_cases h : e ∈ S <;>
    simp [Î,h,Function.comp_def,sub_mul,Finset.sum_sub_distrib] <;>
    simp only [mul_comm (ï _ _),ρ]
lemma Į (w : ὚ V → R) (x y : V ⊕ V → ὚ V)
    (B : ∃ i, w (some i) ≠ w none) :
    ∑ S : ὗ (V ⊕ V), (∏ e ∈ S, (w (x e) * w (y e))) *
      (Î x y S : Matrix _ _ R).det = 0 := by
  let j : Matrix (V ⊕ V) (V ⊕ V) R := Î x y ∅
  let k : Matrix (V ⊕ V) (V ⊕ V) R := λ e i =>
    (w (x e) * w (y e)) * Î x y Finset.univ e i
  let E : V ⊕ V → R := ὦ (λ _ => 1) (λ i => w (some i))
  have D : (k + j).transpose = Matrix.diagonal E * Ę w x y := by
    ext ὆ e
    rw [Matrix.diagonal_mul]
    cases ὆ with
    | inl i =>
      change k e (.inl i) + j e (.inl i) = 1 * (ï i (x e) - ï i (y e))
      simp [k,j,Î]
    | inr i =>
      change k e (.inr i) + j e (.inr i) = w (some i) *
        (ï i (x e) * w (y e) - ï i (y e) * w (x e))
      simp only [k,j,Î,Finset.mem_univ,Finset.notMem_empty,
        ite_true,ite_false,add_zero]
      unfold ï
      split_ifs <;> grind
  have z : (k + j).det = 0 := by
    rw [←Matrix.det_transpose,D,Matrix.det_mul,ū _ _ _ B,mul_zero]
  have C := (Matrix.detRowAlternating (n := V ⊕ V) (R := R)).toMultilinearMap.map_add_univ k j
  change (k + j).det = ∑ S : ὗ (V ⊕ V), Matrix.det (S.piecewise k j) at C
  rw [←z,C]
  apply Finset.sum_congr rfl
  intro S _
  let g (e : V ⊕ V) := if e ∈ S then w (x e) * w (y e) else 1
  have eq : S.piecewise k j =
      Matrix.diagonal g * (Î x y S : Matrix _ _ R) := by
    ext e ὆
    rw [Matrix.diagonal_mul]
    by_cases h : e ∈ S <;> cases ὆ <;>
      simp [Finset.piecewise,k,j,g,Î,h]
  rw [eq,Matrix.det_mul,Matrix.det_diagonal]
  congr 1
  simp [g,Finset.prod_ite_mem]
end
section
open Matrix MvPolynomial
variable {V : Type*} [Ὕ V] [὜ V]
noncomputable def Ç (x y : V ⊕ V → ὚ V) (S : ὗ (V ⊕ V)) : ὚ V →₀ ℕ :=
  ∑ e ∈ S, (Finsupp.single (x e) 1 + Finsupp.single (y e) 1)
lemma ñ (x y : V ⊕ V → ὚ V) (S : ὗ (V ⊕ V)) :
    ∑ v, Ç x y S v = 2 * S.card := by
  induction S using ώ with
  | empty => simp [Ç]
  | insert e S j ih =>
    simp only [Ç,ὸ j,Finsupp.add_apply,
      ό,Finsupp.single_apply,Finset.sum_ite_eq,Finset.mem_univ,
      ite_true,Finset.card_insert_of_notMem j] at *
    omega
omit [Ὕ V] in
lemma ω (x y : V ⊕ V → ὚ V) (S : ὗ (V ⊕ V)) (a : ℤ) :
    (∏ e ∈ S, (X (x e) * X (y e) : MvPolynomial (὚ V) ℤ)) * C a =
      monomial (Ç x y S) a := by
  induction S using ώ with
  | empty => simp [Ç]
  | insert e S f j =>
    rw [Finset.prod_insert f,mul_assoc,j]
    simp [X,monomial_mul,Ç,ὸ f]
lemma Ă [Nonempty V] (x y : V ⊕ V → ὚ V)
    (S : ὗ (V ⊕ V)) (A : (Î x y S : Matrix _ _ ℤ).det ≠ 0) :
    ∃ T : ὗ (V ⊕ V), T ≠ S ∧ Ç x y T = Ç x y S ∧
      (Î x y T : Matrix _ _ ℤ).det ≠ 0 := by
  let P := MvPolynomial (὚ V) ℤ
  have z := Į (X : ὚ V → P) x y
    (show ∃ i : V, (X (some i) : P) ≠ X none from
      ⟨Classical.arbitrary V,by exact X_injective.ne (by simp)⟩)
  have eq (T : ὗ (V ⊕ V)) :
      (Î x y T : Matrix _ _ P).det = C (Î x y T : Matrix _ _ ℤ).det := by
    rw [RingHom.map_det]
    exact ὥ Matrix.det (Š C x y T).symm
  simp only [eq,ω] at z
  let d := Ç x y S
  have B := ὥ (coeff d) z
  simp only [coeff_sum,coeff_zero,coeff_monomial] at B
  by_contra! unique
  apply A
  have k : (∑ T : ὗ (V ⊕ V), if Ç x y T = d then
      (Î x y T : Matrix _ _ ℤ).det else 0) =
      (Î x y S : Matrix _ _ ℤ).det := by
    rw [Finset.sum_eq_single S]
    · simp [d]
    · intro T _ ne
      split_ifs with h
      · exact unique T ne h
      · rfl
    · simp
  simpa [←k,eq_comm] using B
def Ó (x y : V ⊕ V → ὚ V) (S : ὗ (V ⊕ V)) : Prop :=
  ∀ v, ὣ (λ a b => ∃ e ∈ S, x e = a ∧ y e = b) none v
omit [Ὕ V] [὜ V] in
lemma ă (x y : V ⊕ V → ὚ V) (S : ὗ (V ⊕ V)) :
    Ó x y S ↔ ∀ f : V → ℤ,
      (∀ e ∈ S, (x e).elim 0 f = (y e).elim 0 f) → ∀ i, f i = 0 := by
  constructor
  · intro B f C i
    have D (u v) (h : ὣ (λ a b => ∃ e ∈ S, x e = a ∧ y e = b) u v) :
        u.elim 0 f = v.elim 0 f := by
      induction h with
      | rel _ _ h => obtain ⟨e,H,rfl,rfl⟩ := h; exact C e H
      | refl => rfl
      | symm _ _ _ F => exact F.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    exact (D _ _ (B (some i))).symm
  · intro j
    let rel := ὣ (λ a b => ∃ e ∈ S, x e = a ∧ y e = b)
    let f (v : V) : ℤ := if rel none (some v) then 0 else 1
    have k (t : ὚ V) : t.elim 0 f = if rel none t then 0 else 1 := by
      cases t with
      | none => simp [rel,Relation.EqvGen.refl]
      | some => rfl
    have eq (e) (h : e ∈ S) : rel none (x e) ↔ rel none (y e) := by
      have A : rel (x e) (y e) := .rel _ _ ⟨e,h,rfl,rfl⟩
      exact ⟨λ a => .trans _ _ _ a A,λ a => .trans _ _ _ a (.symm _ _ A)⟩
    have zero := j f (λ e h => by rw [k,k,eq e h])
    intro v
    cases v with
    | none => exact .refl _
    | some v =>
      by_contra h
      have := zero v
      simp [f,show ¬rel none (some v) from h] at this
lemma ù (x y : V ⊕ V → ὚ V) (S : ὗ (V ⊕ V)) :
    (Î x y S : Matrix _ _ ℤ).det ≠ 0 ↔
      Ó x y S ∧ Ó x y Sᶜ := by
  rw [ă,ă,ne_eq,←Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro j
    constructor
    · intro f h i
      by_contra nz
      let g : V ⊕ V → ℤ := ὦ (λ _ => 0) f
      apply j
      refine ⟨g,λ z => nz (congrFun z (Sum.inr i)),?_⟩
      funext e
      rw [ô]
      by_cases k : e ∈ S
      · exact (if_pos k).trans (sub_eq_zero.mpr (h e k))
      · rw [if_neg k]; cases x e <;> cases y e <;> simp [g]
    · intro f h i
      by_contra nz
      let g : V ⊕ V → ℤ := ὦ f (λ _ => 0)
      apply j
      refine ⟨g,λ z => nz (congrFun z (Sum.inl i)),?_⟩
      funext e
      rw [ô]
      by_cases k : e ∈ S
      · rw [if_pos k]; cases x e <;> cases y e <;> simp [g]
      · exact (if_neg k).trans (sub_eq_zero.mpr (h e (by simpa using k)))
  · rintro ⟨B,C⟩ ⟨g,ne,eq⟩
    apply ne
    have A (e) := (ô x y S g e).symm.trans (congrFun eq e)
    funext i
    cases i with
    | inr i => exact B (g ∘ Sum.inr) (λ e h => sub_eq_zero.mp ((if_pos h).symm.trans (A e))) i
    | inl i => exact C (g ∘ Sum.inl) (λ e h =>
        sub_eq_zero.mp ((if_neg (Finset.mem_compl.mp h)).symm.trans (A e))) i
lemma ě [Nonempty V] (x y : V ⊕ V → ὚ V)
    (S : ὗ (V ⊕ V)) (h : Ó x y S) (j : Ó x y Sᶜ) :
    ∃ T : ὗ (V ⊕ V), T ≠ S ∧ Ç x y T = Ç x y S ∧
      Ó x y T ∧ Ó x y Tᶜ := by
  obtain ⟨T,ne,f,q⟩ := Ă x y S
    ((ù x y S).mpr ⟨h,j⟩)
  exact ⟨T,ne,f,(ù x y T).mp q⟩
lemma Ŕ {s : ℕ} [Nonempty (ᾋ s)]
    (A B : ᾋ (s+1) ≃ ὚ (ᾋ s)) :
    let left : ᾋ s ⊕ ᾋ s → ὚ (ᾋ s) :=
      ὦ (λ i => A i.castSucc) (λ i => B i.castSucc)
    let right : ᾋ s ⊕ ᾋ s → ὚ (ᾋ s) :=
      ὦ (λ i => A i.succ) (λ i => B i.succ)
    let k := Finset.univ.map (Ὢ (α := ᾋ s) (β := ᾋ s))
    ∃ T : ὗ (ᾋ s ⊕ ᾋ s), T ≠ k ∧
      Ç left right T = Ç left right k ∧
      Ó left right T ∧ Ó left right Tᶜ ∧
      (∃ i : ᾋ s, Sum.inr i ∉ T) ∧ (∃ j : ᾋ s, Sum.inl j ∈ T) := by
  intro left right k
  suffices both : Ó left right k ∧ Ó left right kᶜ by
    obtain ⟨T,ne,d,D,C⟩ := ě left right k both.1 both.2
    have card : T.card = k.card := by
      have h := ñ left right T
      rw [d,ñ] at h
      omega
    refine ⟨T,ne,d,D,C,?_,?_⟩
    · by_contra! all
      apply ne
      apply Eq.symm
      apply Finset.eq_of_subset_of_card_le _ card.le
      intro e H
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp H
      exact all i
    · by_contra! none
      apply ne
      apply Finset.eq_of_subset_of_card_le _ card.ge
      rintro (i|i) hi
      · exact False.elim (none i hi)
      · simp [k]
  constructor
  all_goals rw [ă]; intro f H i
  · have G (j : ᾋ s) : (B j.castSucc).elim 0 f = (B j.succ).elim 0 f :=
      H (.inr j) (by simp [k])
    have all (j : ᾋ (s+1)) : (B 0).elim 0 f = (B j).elim 0 f := by
      induction j using Fin.induction with
      | zero => rfl
      | succ j J => exact J.trans (G j)
    simpa using (all (B.symm (some i))).symm.trans (all (B.symm none))
  · have G (j : ᾋ s) : (A j.castSucc).elim 0 f = (A j.succ).elim 0 f :=
      H (.inl j) (by simp [k])
    have all (j : ᾋ (s+1)) : (A 0).elim 0 f = (A j).elim 0 f := by
      induction j using Fin.induction with
      | zero => rfl
      | succ j J => exact J.trans (G j)
    simpa using (all (A.symm (some i))).symm.trans (all (A.symm none))
end
section
variable {V : Type*} [Ὕ V] [὜ V]
def Ú (E : ὖ (Ὑ V)) : ὖ V := E.bind Sym2.toMultiset
end
lemma ŉ {V : Type*} [Ὕ V] [὜ V]
    (G : ὞ V) [DecidableRel G.Adj] (deg : G.IsCycles) (v : V)
    (E : (G.neighborSet v).Nonempty) (B : ∀ a b, G.Adj a b → G.Reachable v a) :
    ∃ C : ὠ (Ὗ V), C.length = G.edgeFinset.card ∧
      (C.edges : ὖ (Ὑ V)) = G.edgeFinset.val := by
  let K := G.connectedComponentMk v
  obtain ⟨p,J,verts⟩ := deg.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := K) (v := v) rfl E
  have mem (e : Ὑ V) : e ∈ p.edges ↔ e ∈ G.edgeFinset := by
    constructor
    · exact λ h => mem_edgeFinset.mpr (p.edges_subset_edgeSet h)
    · intro h
      induction e using Ὤ with
      | h a b =>
        have adj := mem_edgeFinset.mp h
        have L : a ∈ p.toSubgraph.verts := by
          rw [verts]
          exact ConnectedComponent.sound (B a b adj).symm
        have := (J.adj_toSubgraph_iff_of_isCycles deg L b).mpr adj
        exact p.mem_edges_toSubgraph.mp this
  have edges : (p.edges : ὖ (Ὑ V)) = G.edgeFinset.val := by
    apply Multiset.ext.mpr
    intro e
    by_cases h : e ∈ p.edges
    · exact (Ὦ.mp (show (p.edges : ὖ (Ὑ V)).Nodup from J.isTrail.edges_nodup) _ h).trans
        (Ὦ.mp G.edgeFinset.nodup _ ((mem e).mp h)).symm
    · exact (count_eq_zero.mpr h).trans (count_eq_zero.mpr (λ Y => h ((mem e).mpr Y))).symm
  have sub (e) (U : e ∈ p.edges) : e ∈ (Ὗ V).edgeSet := by
    induction e using Ὤ with
    | h a b => exact (show G.Adj a b from p.edges_subset_edgeSet U).ne
  let q := p.transfer (Ὗ V) sub
  have X : q.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    have H := Walk.isCycle_iff_isPath_tail_and_le_length.mp J
    refine ⟨?_,by simpa [q] using H.2⟩
    rw [Walk.isPath_def, q.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by simp [q]; have := J.three_le_length; omega))]
    simpa [q] using J.support_nodup
  refine ⟨⟨v,q,X⟩,?_,?_⟩
  · have Q := ὥ Multiset.card edges
    change q.length = _
    simpa [q] using Q
  · change (q.edges : ὖ (Ὑ V)) = _
    simpa [q] using edges
lemma ţ {V : Type*} [὜ V] [Ὕ V]
    (E : ὖ (Ὑ V)) (simple : ∀ z, s(z,z) ∉ E) (x : V) :
    (∑ y, E.count s(x,y)) = (Ú E).count x := by
  induction E using ὰ with
  | empty => simp [Ú]
  | cons e E B =>
    induction e using Ὤ with
    | h a b =>
      have ne : a ≠ b := by rintro rfl; exact simple a (by simp)
      have tail (z : V) : s(z,z) ∉ E := λ h => simple z (by simp [h])
      have j : Ú (s(a,b) ::ₘ E) = a ::ₘ b ::ₘ Ú E := by
        rw [Ú,cons_bind]
        change ({a,b} : ὖ V) + E.bind Sym2.toMultiset = _
        simp [Ú]
      simp only [count_cons,ό,B tail,j]
      by_cases k : x = a
      · subst x
        have eq (y : V) : s(a,y) = s(a,b) ↔ y = b := by simp [ne]
        simp [eq,ne]
      by_cases A : x = b
      · subst x
        have eq (y : V) : s(b,y) = s(a,b) ↔ y = a := by simp [k]
        simp [eq,k]
      · have eq (y : V) : s(x,y) ≠ s(a,b) := by simp [k,A]
        simp [eq,k,A]
lemma Ŷ {V : Type*} [὜ V] [Ὕ V]
    (E : ὖ (Ὑ V)) (P : E.Nodup) (simple : ∀ z, s(z,z) ∉ E)
    (H : ∀ x ∈ Ú E, (Ú E).count x = 2)
    (v w : V) (K : s(v,w) ∈ E)
    (D : ∀ x y, s(x,y) ∈ E → Relation.ReflTransGen (λ a b => s(a,b) ∈ E) v x) :
    ∃ C : ὠ (Ὗ V), C.length = E.card ∧ (C.edges : ὖ _) = E := by
  let G : ὞ V := {
    Adj := λ a b => s(a,b) ∈ E
    symm := ⟨λ a b h => Ὣ ▸ h⟩
    loopless := ⟨simple⟩ }
  have mem (e : Ὑ V) : e ∈ G.edgeFinset ↔ e ∈ E := by
    induction e using Ὤ with
    | h a b => exact mem_edgeFinset
  have edges : G.edgeFinset.val = E := by
    apply Multiset.ext.mpr
    intro e
    by_cases h : e ∈ E
    · exact (Ὦ.mp G.edgeFinset.nodup e ((mem e).mpr h)).trans
        (Ὦ.mp P e h).symm
    · exact (count_eq_zero.mpr (λ X => h ((mem e).mp X))).trans (count_eq_zero.mpr h).symm
  have deg : G.IsCycles := by
    intro x J
    obtain ⟨a,Y⟩ := J
    have W : x ∈ Ú E := mem_bind.mpr
      ⟨s(x,a),Y,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left ..)⟩
    have B : G.neighborFinset x = Finset.univ.filter (λ y => s(x,y) ∈ E) := by
      ext y; simp only [mem_neighborFinset,Finset.mem_filter,Finset.mem_univ,true_and]; rfl
    have count (y : V) : E.count s(x,y) = if s(x,y) ∈ E then 1 else 0 := by
      split_ifs with h
      · exact Ὦ.mp P _ h
      · exact count_eq_zero.mpr h
    have eq := ţ E simple x
    simp_rw [count] at eq
    rw [←Finset.card_filter,←B,H x W] at eq
    rw [Set.ncard_eq_toFinset_card,←eq]
    congr 1
    ext y; simp
  have L (x y : V) (h : G.Adj x y) : G.Reachable v x := by
    have Q := D x y h
    clear h
    induction Q with
    | refl => exact .rfl
    | tail _ last U => exact U.trans (show G.Adj _ _ from last).reachable
  obtain ⟨C,l,e⟩ := ŉ G deg v ⟨w,K⟩ L
  exact ⟨C,l.trans (ὥ Multiset.card edges),e.trans edges⟩
section
variable {V D : Type*} [὜ V] [὜ D]
def Ý (S : ὗ D) (a b : D → V) (L : D → ὘ V) :=
  ∑ e ∈ S, À (a e) (L e) (b e)
def Õ (S : ὗ D) (a b : D → V) : ὖ V :=
  ∑ e ∈ S, ({a e,b e} : ὖ V)
def à (S : ὗ D) (L : D → ὘ V) : ὖ V :=
  ∑ e ∈ S, (L e : ὖ V)
omit [὜ V] [὜ D] in
lemma ų (a b : V) (L : ὘ V) :
    Ú (À a L b) = a ::ₘ b ::ₘ ((L : ὖ V) + L) := by
  induction L generalizing a with
  | nil => simp [À,Ú]; rfl
  | cons t L j =>
    change Ú (s(a,t) ::ₘ À t L b) = _
    rw [Ú,cons_bind]
    change ({a,t} : ὖ V) + Ú (À t L b) = _
    rw [j,show ({a,t} : ὖ V) = {a} + {t} from (ᾅ ..).symm]
    simp only [←Multiset.cons_coe,←ᾅ]; abel
omit [὜ V] in
lemma Ņ (S : ὗ D) (a b : D → V) (L : D → ὘ V) :
    Ú (Ý S a b L) = Õ S a b + à S L + à S L := by
  induction S using ώ with
  | empty => simp [Ý,Õ,à,Ú]
  | insert t S k j =>
    simp only [Ý,Õ,à,ὸ k] at j ⊢
    rw [show ∀ E F : ὖ (Ὑ V), Ú (E+F) = Ú E + Ú F
      from λ E F => add_bind E F Sym2.toMultiset,ų,j]
    rw [show ({a t,b t} : ὖ V) = {a t} + {b t} from (ᾅ ..).symm]
    simp only [←ᾅ]; abel
omit [὜ V] [὜ D] in
lemma Ũ (E : ὖ (Ὑ V)) (a b : V) (L : ὘ V)
    (sub : ∀ e ∈ À a L b, e ∈ E) :
    ∀ t ∈ a :: (L ++ [b]), Relation.ReflTransGen (λ i j => s(i,j) ∈ E) a t := by
  induction L generalizing a with
  | nil =>
    intro t k
    simp at k
    rcases k with rfl|rfl
    · exact .refl
    · exact .single (sub _ (by simp [À]))
  | cons w L q =>
    intro t k
    rcases ᾁ.mp k with rfl|h
    · exact .refl
    · exact (.single (sub _ (by simp [À])) : Relation.ReflTransGen _ a w).trans
        (q w (λ e v => sub e (by simp [À,v])) t h)
omit [὜ V] [὜ D] in
lemma Ι (a b t u : V) (L : ὘ V) (h : s(t,u) ∈ À a L b) :
    t ∈ a :: (L ++ [b]) := by
  induction L generalizing a with
  | nil => simp [À] at h ⊢; grind
  | cons w L f =>
    rcases Multiset.mem_cons.mp h with eq|tail
    · simp at eq ⊢; grind
    · exact ὶ _ (f w tail)
omit [὜ V] in
lemma ϻ (S : ὗ D) (a b : D → V) (L : D → ὘ V) :
    (Ý S a b L).card = ∑ e ∈ S, ((L e).length+1) := by
  have j (x y : V) (K : ὘ V) : (À x K y).card = K.length + 1 := by
    induction K generalizing x with
    | nil => simp [À]
    | cons v K k => simp [À,k]
  change (Ý S a b L).card = _
  induction S using ώ with
  | empty => simp [Ý]
  | insert i S q k =>
    unfold Ý at k ⊢
    rw [ὸ q,card_add,j,k,ὸ q]
lemma Ī [Ὕ V] (S : ὗ D) (a b : D → V) (L : D → ὘ V)
    (ᾐ : (Ý S a b L).Nodup) (B : ∀ z, s(z,z) ∉ Ý S a b L)
    (deg : ∀ z ∈ Õ S a b, (Õ S a b).count z = 2)
    (A : (à S L).Nodup) (Y : Disjoint (Õ S a b) (à S L))
    (e₀ : D) (X : e₀ ∈ S)
    (Z : ∀ e ∈ S, ὣ (λ u v => ∃ i ∈ S, a i = u ∧ b i = v) (a e₀) (a e)) :
    ∃ C : ὠ (Ὗ V), (C.edges : ὖ _) = Ý S a b L ∧
      C.length = ∑ e ∈ S, ((L e).length+1) := by
  let E := Ý S a b L
  let U := Relation.ReflTransGen (λ i j => s(i,j) ∈ E)
  have sub (i) (P : i ∈ S) (k) (ᾒ : k ∈ À (a i) (L i) (b i)) : k ∈ E :=
    Multiset.mem_of_le (Finset.single_le_sum (f := λ i => À (a i) (L i) (b i))
      (λ _ _ => zero_le _) P) ᾒ
  have symm (u v : V) (h : U u v) : U v u := by
    induction h with
    | refl => exact .refl
    | tail prev last Q => exact (.single (Ὣ ▸ last) : U _ _).trans Q
  have W (u v : V) (h : ὣ (λ u v => ∃ i ∈ S, a i = u ∧ b i = v) u v) :
      U u v := by
    induction h with
    | rel _ _ h =>
      obtain ⟨i,P,rfl,rfl⟩ := h
      exact Ũ E _ _ _ (sub i P) _ (by simp)
    | refl => exact .refl
    | symm _ _ _ Q => exact symm _ _ Q
    | trans _ _ _ _ _ Q ᾎ => exact Q.trans ᾎ
  have J (x y : V) (h : s(x,y) ∈ E) : U (a e₀) x := by
    have K (ᾍ : ὗ D) (m : s(x,y) ∈ Ý ᾍ a b L) :
        ∃ i ∈ ᾍ, s(x,y) ∈ À (a i) (L i) (b i) := by
      induction ᾍ using ώ with
      | empty => simp [Ý] at m
      | insert i ᾍ P Q =>
        simp only [Ý,ὸ P,mem_add] at m
        rcases m with h|h
        · exact ⟨i,Finset.mem_insert_self ..,h⟩
        · obtain ⟨j,ᾓ,ᾎ⟩ := Q h
          exact ⟨j,Finset.mem_insert_of_mem ᾓ,ᾎ⟩
    obtain ⟨i,P,h⟩ := K S h
    exact (W _ _ (Z i P)).trans
      (Ũ _ _ _ _ (sub i P) _ (Ι _ _ _ _ _ h))
  have H (t : V) (h : t ∈ Ú E) : (Ú E).count t = 2 := by
    change t ∈ Ú (Ý S a b L) at h
    rw [Ņ] at h
    change (Ú (Ý S a b L)).count t = _
    rw [Ņ,count_add,count_add]
    by_cases ᾌ : t ∈ Õ S a b
    · have ᾏ : t ∉ à S L := Multiset.disjoint_left.mp Y ᾌ
      simp [deg _ ᾌ,count_eq_zero.mpr ᾏ]
    · have mem : t ∈ à S L := by simpa [ᾌ] using h
      simp [count_eq_zero.mpr ᾌ,Ὦ.mp A _ mem]
  have first : ∃ w, s(a e₀,w) ∈ E := by
    cases h : L e₀ with
    | nil => exact ⟨b e₀,sub _ X _ (by simp [h,À])⟩
    | cons t ts => exact ⟨t,sub _ X _ (by simp [h,À])⟩
  obtain ⟨w,ᾑ⟩ := first
  obtain ⟨C,l,e⟩ := Ŷ E ᾐ B H _ _ ᾑ J
  refine ⟨C,e,l.trans ?_⟩
  exact ϻ S a b L
lemma ļ [Ὕ V] (S T : ὗ D) (sub : T ⊆ S)
    (a b : D → V) (L : D → ὘ V) (J : ὖ V) (Z : J.Nodup)
    (H : Õ S a b = (J+J)+(J+J)) (G : Õ T a b = J+J)
    (Y : (à S L).Nodup) (R : Disjoint J (à S L))
    (P : Ë V) (full : Â P + Ý S a b L ∈ Æ V)
    (q : ∀ U ∈ [T,S \ T], ∃ e₀ ∈ U, ∀ e ∈ U,
      ὣ (λ u v => ∃ i ∈ U, a i = u ∧ b i = v) (a e₀) (a e)) :
    ∃ C : Ë V, Â C ∈ Æ V ∧ C.map ὡ =
      (∑ e ∈ T, ((L e).length+1)) ::ₘ (∑ e ∈ S \ T, ((L e).length+1)) ::ₘ
        P.map ὡ := by
  have E : Õ (S \ T) a b = J+J := by
    apply add_right_cancel (b := Õ T a b)
    change (∑ i ∈ S \ T, ({a i,b i} : ὖ V)) + _ = _
    rw [show Õ T a b = ∑ i ∈ T, ({a i,b i} : ὖ V) by rfl,Finset.sum_sdiff sub]
    exact H.trans (ὥ ((J+J)+·) G.symm)
  have k (U : ὗ D) (mem : U ∈ [T,S \ T]) (le : U ⊆ S)
      (count : Õ U a b = J+J) :
      ∃ C : ὠ (Ὗ V), (C.edges : ὖ _) = Ý U a b L ∧
        C.length = ∑ i ∈ U, ((L i).length+1) := by
    have ᾍ : Ý U a b L ≤ é V := by
      apply le_trans _ (Ġ full)
      exact (Finset.sum_le_sum_of_subset_of_nonneg le (λ _ _ _ => zero_le _)).trans
        (Multiset.le_add_left ..)
    have ᾌ : à U L ≤ à S L :=
      Finset.sum_le_sum_of_subset_of_nonneg le (λ _ _ _ => zero_le _)
    have W {α} [὜ α] {A B : ὖ α} (ᾓ : A ≤ B) (h : B.Nodup) : A.Nodup :=
      Ὧ.mpr (λ e => (le_iff_count.mp ᾓ e).trans (Ὧ.mp h e))
    obtain ⟨e,ᾐ,Q⟩ := q U mem
    apply Ī U a b L (W ᾍ (Ὗ V).edgeFinset.nodup) _ _
      (W ᾌ Y) _ e ᾐ Q
    · intro z h; exact (show z ≠ z from mem_edgeFinset.mp (mem_of_le ᾍ h)) rfl
    · intro z X
      rw [count] at X ⊢
      have h := Ὦ.mp Z z ((mem_add.mp X).elim id id)
      simp [h]
    · apply Multiset.disjoint_left.mpr
      intro z X K
      rw [count] at X
      exact Multiset.disjoint_left.mp R ((mem_add.mp X).elim id id) (mem_of_le ᾌ K)
  obtain ⟨A,ᾒ,ᾏ⟩ := k T (by simp) sub G
  obtain ⟨B,ᾑ,ᾎ⟩ := k (S \ T) (by simp) Finset.sdiff_subset E
  refine ⟨A ::ₘ B ::ₘ P,?_,by simp [ᾏ,ᾎ]⟩
  simp only [Â,cons_bind] at full ⊢
  rw [ᾒ,ᾑ]
  rw [show Ý S a b L = Ý (S \ T) a b L + Ý T a b L from
    (Finset.sum_sdiff sub).symm] at full
  convert full using 1
  abel
end
lemma Χ {V : Type*} (L : ὘ V) (h : 2 ≤ L.length) :
    ∃ q M p, L = q :: (M ++ [p]) := by
  obtain ⟨q,W,rfl⟩ := ή (show L ≠ [] by rintro rfl; simp at h)
  obtain ⟨p,M,e⟩ := ή (show W.reverse ≠ [] by simp; rintro rfl; simp at h)
  exact ⟨q,M.reverse,p,by simpa using ὥ (λ w => q :: w.reverse) e⟩
lemma ŵ {V} (u p : V) (L : ὘ V) :
    À u (L ++ [p]) u = À p (u :: L) p := by
  rw [á u p u L [],À,À,←singleton_add,add_comm]
lemma ἀ {V} (x y u v : V) (L : ὘ V) (f : s(u,v) ∈ À x L y) :
    u ∈ x :: (L ++ [y]) := by
  induction L generalizing x with
  | nil => simp [À] at f ⊢; grind
  | cons t L j =>
    rcases Multiset.mem_cons.mp f with h|h
    · simp at h ⊢; grind
    · exact ὶ _ (j _ h)
lemma ϯ {n} (C : ὠ (Ὗ (ᾋ n))) (u v : ᾋ n)
    (D : s(u,v) ∈ C.edges) :
    ∃ q M, (u :: v :: (M ++ [q])).Nodup ∧
      (C.edges : ὖ (Ὑ (ᾋ n))) = À u (v :: (M ++ [q])) u ∧
      C.length = M.length + 3 := by
  obtain ⟨L,B,E,A,edges,_⟩ := í C u (C.walk.fst_mem_support_of_mem_edges D)
  obtain ⟨i,M,j,rfl⟩ := Χ L E
  have mem : s(u,v) ∈ À u (i :: (M ++ [j])) u := edges ▸ D
  rw [À,á i j u M []] at mem
  have ne : u ≠ i ∧ u ≠ j ∧ u ∉ M := by simp [List.nodup_cons] at B; grind
  have choose : v = i ∨ v = j := by
    rcases Multiset.mem_cons.mp mem with eq|h
    · simp at eq; grind
    · rcases mem_add.mp h with h|h
      · have := ἀ _ _ _ _ _ h
        simp_all
      · simp [À] at h; grind
  rcases choose with rfl|rfl
  · exact ⟨j,M,B,edges,by simp at A; omega⟩
  · refine ⟨i,M.reverse,?_,?_,by simp at A ⊢; omega⟩
    · simp [List.nodup_cons,ά] at B ⊢; grind
    · rw [edges]
      simpa [List.reverse_cons,List.append_assoc] using (ģ u u (i :: (M ++ [v]))).symm
lemma Ō {n} (P : Ë (ᾋ n)) (A B : ὠ (Ὗ (ᾋ n)))
    (full : Â (A ::ₘ B ::ₘ P) ∈ Æ (ᾋ n)) (u v : ᾋ n)
    (ᾎ : u ∈ A.walk.support) (ᾍ : v ∉ A.walk.support)
    (R : s(u,v) ∈ B.edges) (lb : 4 ≤ B.length) :
    (∃ C : Ë (ᾋ n), Â C ∈ Æ (ᾋ n) ∧
      C.map ὡ = (A.length+1) ::ₘ (B.length-1) ::ₘ P.map ὡ) ∨
    (∃ Q : Ë (ᾋ n), Q.map ὡ = P.map ὡ ∧
      Â Q + ((A.edges : ὖ (Ὑ (ᾋ n))).map (Sym2.map (Equiv.swap u v)) +
        (B.edges : ὖ (Ὑ (ᾋ n)))) ∈ Æ (ᾋ n)) := by
  obtain ⟨L,Y,X,U,edges,K⟩ := í A u ᾎ
  obtain ⟨q,M,p,rfl⟩ := Χ L X
  obtain ⟨b,W,Z,ᾏ,D⟩ := ϯ B u v R
  obtain ⟨w,N,rfl⟩ := ή (show W ≠ [] by rintro rfl; simp at D; omega)
  have V : (A.edges : ὖ _) = À p (u :: q :: M) p := by
    rw [edges]; exact ŵ u p (q :: M)
  have eb' : (B.edges : ὖ _) = À b (u :: v :: w :: N) b := by
    rw [ᾏ]; exact ŵ u b (v :: w :: N)
  have H : (p :: u :: q :: M).Nodup := (List.perm_append_singleton p (u :: q :: M)).nodup_iff.mp Y
  have T : (b :: u :: v :: w :: N).Nodup := (List.perm_append_singleton b (u :: v :: w :: N)).nodup_iff.mp Z
  have j : v ∉ p :: u :: q :: M := by
    have h := mt (K v).1 ᾍ
    simp at h ⊢; grind
  have ὆ : Â P + (À p (u :: q :: M) p + À b (u :: v :: w :: N) b) ∈ Æ (ᾋ n) := by
    simp only [Â,cons_bind] at full
    rw [V,eb'] at full
    unfold Â
    convert full using 1
    abel
  obtain ⟨C,l,c⟩|⟨Q,lQ,hQ⟩ := κ p u q b v w M N H T j P ὆
  · left
    refine ⟨C,l,?_⟩
    have ᾌ : A.length+1 = M.length+4 := by simp at U; omega
    have lb' : B.length-1 = N.length+3 := by simp at D; omega
    simpa [ᾌ,lb'] using c
  · right
    refine ⟨Q,lQ,?_⟩
    have G (t : ᾋ n) (h : t ∈ p :: q :: M) : Equiv.swap u v t = t := by
      apply Ὥ <;> simp [List.nodup_cons] at H j h <;> grind
    have J : M.map (Equiv.swap u v) = M := by
      conv_rhs => rw [←List.map_id M]
      exact List.map_congr_left (λ t h => G t (by simp [h]))
    rw [V,eb',ä]
    simpa [G p (by simp),G q (by simp),J] using hQ
def å {s : ℕ} (T : ὗ (ᾋ s ⊕ ᾋ s)) (b : ᾋ s → ᾋ s ⊕ ᾋ s) :
    ὗ (ᾋ (s+1)) := (Finset.univ.filter (λ i => b i ∈ T)).image Fin.castSucc
lemma ŋ {s : ℕ} [Nonempty (ᾋ s)]
    (A B : ᾋ (s+1) ≃ ὚ (ᾋ s)) (k H : ὖ (ᾋ (s+1)))
    (gap : k.card+2 ≤ H.card) (G : Prop) (R : ὖ (ᾋ (s+1)) → Prop)
    (J : R H)
    (ὕ : ∀ (i j : ᾋ (s+1)) Z, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      R (i ::ₘ Z) → G ∨ R (j ::ₘ Z))
    (C :
      let l : ᾋ s ⊕ ᾋ s → ὚ (ᾋ s) :=
        ὦ (λ i => A i.castSucc) (λ i => B i.castSucc)
      let r : ᾋ s ⊕ ᾋ s → ὚ (ᾋ s) :=
        ὦ (λ i => A i.succ) (λ i => B i.succ)
      let E := Finset.univ.map (Ὢ (α := ᾋ s) (β := ᾋ s))
      ∀ T : ὗ (ᾋ s ⊕ ᾋ s), Ç l r T = Ç l r E →
        Ó l r T → Ó l r Tᶜ → ∀ Z, R Z →
        (k.filter (· ∈ å T Sum.inl)).card +
          (Z.filter (· ∈ insert (ὧ s) (å T Sum.inr))).card = k.card+1 → G) : G := by
  obtain ⟨T,_,deg,c₁,c₂,⟨j,K⟩,_⟩ := Ŕ A B
  have D : j.castSucc ∉ insert (ὧ s) (å T Sum.inr) := by
    intro h
    rcases Finset.mem_insert.mp h with e|h
    · have eq := ὥ Fin.val e
      have := j.isLt
      simp at eq
      omega
    · obtain ⟨i,Q,eq⟩ := Finset.mem_image.mp h
      have e : i = j := Fin.ext (ὥ (λ z : ᾋ (s+1) => z.val) eq)
      exact K (e ▸ (Finset.mem_filter.mp Q).2)
  have bound : (k.filter (· ∈ å T Sum.inl)).card ≤ k.card :=
    Multiset.card_le_card (Multiset.filter_le ..)
  exact ĕ G R _ (ὧ s) j.castSucc (Finset.mem_insert_self ..)
    D H _ (k.card+1) (by omega) (by omega) J ὕ (C T deg c₁ c₂)
lemma ϑ {D V : Type*} [὜ D] [὜ V]
    (S : ὗ D) (x y : D → V) (v : V) :
    (Õ S x y).count v =
      ∑ e ∈ S, ((if v = x e then 1 else 0) + (if v = y e then 1 else 0)) := by
  induction S using ώ with
  | empty => simp [Õ]
  | insert e S k j =>
    unfold Õ at j ⊢
    rw [ὸ k,ὸ k,count_add,j]
    congr 1
    change count v (x e ::ₘ {y e}) = _
    simp [count_cons,count_singleton,add_comm]
lemma Ε {V W : Type*} [὜ V] [὜ W]
    (x y : V ⊕ V → ὚ V) (j : ὚ V → W) (S T : ὗ (V ⊕ V))
    (B : Ç x y S = Ç x y T) :
    Õ S (j ∘ x) (j ∘ y) = Õ T (j ∘ x) (j ∘ y) := by
  have z : Õ S x y = Õ T x y := by
    ext v
    have A (U : ὗ (V ⊕ V)) : Ç x y U v = (Õ U x y).count v := by
      rw [ϑ]
      induction U using ώ with
      | empty => simp [Ç]
      | insert e U D C =>
        unfold Ç at C ⊢
        rw [ὸ D,ὸ D,Finsupp.add_apply,C,Finsupp.add_apply]
        simp only [Finsupp.single_apply,eq_comm]
    exact (A S).symm.trans ((ὥ (λ f : ὚ V →₀ ℕ => f v) B).trans (A T))
  have k (U : ὗ (V ⊕ V)) : (Õ U x y).map j =
      Õ U (j ∘ x) (j ∘ y) := by
    induction U using ώ with
    | empty => simp [Õ]
    | insert e U D C =>
      unfold Õ at C ⊢
      simp only [ὸ D,map_add,C]
      rfl
  rw [←k,←k,z]
section
variable {V : Type*}
def Ä (B : ὘ (V × ὘ V)) := B.flatMap (λ p => p.1 :: p.2)
lemma ϕ [὜ V] (J : ὗ V) (k : ὘ V) :
    ∃ (L : ὘ V) (B : ὘ (V × ὘ V)), k = L ++ Ä B ∧
      (∀ x ∈ L, x ∉ J) ∧ ∀ p ∈ B, p.1 ∈ J ∧ ∀ x ∈ p.2, x ∉ J := by
  induction k with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons x k z =>
    obtain ⟨L,B,rfl,j,Ἶ⟩ := z
    by_cases q : x ∈ J
    · exact ⟨[],(x,L)::B,rfl,by simp,by simpa using And.intro (And.intro q j) Ἶ⟩
    · exact ⟨x::L,B,rfl,by simpa using And.intro q j,Ἶ⟩
lemma Δ {B : ὘ (V × ὘ V)} (g : (Ä B).Nodup) :
    (B.map ὤ).Nodup := by
  induction B with
  | nil => simp
  | cons p B j =>
    simp only [Ä,List.flatMap_cons,List.cons_append,὾,
      ά,List.mem_append,not_or] at g
    simp only [ᾉ,὾,ᾀ,not_exists]
    refine ⟨?_,j g.2.2.1⟩
    rintro t ⟨ht,eq⟩
    exact g.1.2 (ᾂ.mpr ⟨t,ht,by simp [eq]⟩)
lemma ĉ (B : ὘ (V × ὘ V)) :
    (B.flatMap Prod.snd).Sublist (Ä B) := by
  induction B with
  | nil => exact .slnil
  | cons p B g =>
    exact List.Sublist.cons _ (g.append_left p.2)
lemma ϫ (B : ὘ (V × ὘ V)) :
    (Ä B).length = B.length + (B.map (λ p => p.2.length)).sum := by
  induction B with
  | nil => rfl
  | cons p B ih =>
    simp only [Ä,List.flatMap_cons,List.length_append,List.length_cons,ᾉ,
      List.sum_cons] at *
    omega
lemma ι [὜ V] (J : ὗ V) (B : ὘ (V × ὘ V))
    (Ἷ : ∀ p ∈ B, p.1 ∈ J ∧ ∀ x ∈ p.2, x ∉ J) (x : V) :
    x ∈ B.map ὤ ↔ x ∈ Ä B ∧ x ∈ J := by
  simp only [ᾀ,Ä,ᾂ,ᾁ]
  constructor
  · rintro ⟨p,h,rfl⟩
    exact ⟨⟨p,h,Or.inl rfl⟩,(Ἷ p h).1⟩
  · rintro ⟨⟨p,h,eq|mem⟩,hx⟩
    · exact ⟨p,h,eq.symm⟩
    · exact False.elim ((Ἷ p h).2 _ mem hx)
lemma ł {n} (C : Ì n) (x : ᾋ n) :
    x ∈ Á C ↔ x ∈ C.walk.support := by
  simp only [Á,὿]
  constructor
  · exact έ
  · intro h
    rw [← C.walk.cons_tail_support,ᾁ] at h
    rcases h with rfl|h
    · rw [← C.walk.support_tail_of_not_nil C.isCycle.not_nil]
      exact C.walk.tail.end_mem_support
    · exact h
structure Ê {n : ℕ} (C : Ì n) (J : ὗ (ᾋ n)) where
  first : ᾋ n
  ἡ : ὘ (ᾋ n)
  Ἶ : ὘ (ᾋ n × ὘ (ᾋ n))
  ἢ : first ∈ J
  Ἷ : ∀ p ∈ (first,ἡ) :: Ἶ, p.1 ∈ J ∧ ∀ x ∈ p.2, x ∉ J
  simple : (first :: (ἡ ++ Ä Ἶ)).Nodup
  ἣ : ∀ x, x ∈ first :: (ἡ ++ Ä Ἶ) ↔ x ∈ Á C
  ἤ : (C.edges : ὖ _) = À first (ἡ ++ Ä Ἶ) first
  length_eq : C.length = (ἡ ++ Ä Ἶ).length + 1
lemma č {n} (C : Ì n) {J : ὗ (ᾋ n)} (sub : J ⊆ Á C)
    {x} (w : x ∈ J) : ∃ D : Ê C J, D.first = x := by
  obtain ⟨z,E,_,q,edges,k⟩ := í C x ((ł C x).mp (sub w))
  obtain ⟨L,B,rfl,j,Ἷ⟩ := ϕ J z
  exact ⟨⟨x,L,B,w,by simpa using And.intro (And.intro w j) Ἷ,E,
    λ v => (k v).trans (ł C v).symm,edges,q⟩,rfl⟩
lemma Μ (p : V × ὘ V) (B : ὘ (V × ὘ V)) (z : V) :
    À p.1 (p.2 ++ Ä B) z = ∑ i : ᾋ (p::B).length,
      À ((p::B).get i).1 ((p::B).get i).2 (((p::B)[i.val+1]?).elim z ὤ) := by
  induction B generalizing p with
  | nil => simp [Ä]
  | cons q B j =>
    conv_rhs => change ∑ i : ᾋ ((q :: B).length+1), _
    rw [Fin.sum_univ_succ]
    change À p.1 (p.2 ++ q.1 :: (q.2 ++ Ä B)) z = _
    rw [á,j q]
    rfl
namespace Ê
variable {n} {C : Ì n} {J : ὗ (ᾋ n)} (D : Ê C J)
def ἠ := (D.first,D.ἡ) :: D.Ἶ
def Ὁ := D.ἠ.flatMap Prod.snd
lemma Ὂ : D.Ὁ.Nodup :=
  D.simple.sublist (ĉ D.ἠ)
lemma Ὃ (x) (f : x ∈ D.Ὁ) : x ∈ Á C ∧ x ∉ J := by
  obtain ⟨p,g,d⟩ := ᾂ.mp f
  exact ⟨(D.ἣ x).mp ((ĉ D.ἠ).subset f),
    (D.Ἷ p g).2 x d⟩
lemma Ὄ : (C.edges : ὖ _) = ∑ i : ᾋ D.ἠ.length,
    À (D.ἠ.get i).1 (D.ἠ.get i).2
      ((D.ἠ[i.val+1]?).elim D.first ὤ) :=
  D.ἤ.trans (Μ (D.first,D.ἡ) D.Ἶ D.first)
lemma Ὅ (sub : J ⊆ Á C) : (D.ἠ.map ὤ).toFinset = J := by
  ext x
  rw [὿,ι J D.ἠ D.Ἷ]
  change (x ∈ D.first :: (D.ἡ ++ Ä D.Ἶ) ∧ _) ↔ _
  rw [D.ἣ]
  exact ⟨And.right,λ h => ⟨sub h,h⟩⟩
lemma ὎ (sub : J ⊆ Á C) : D.ἠ.length = J.card := by
  have f := ὥ Finset.card (D.Ὅ sub)
  simpa only [ὴ (Δ (B := D.ἠ) D.simple),List.length_map] using f
def ὏ : ὖ (ᾋ D.ἠ.length) :=
  Finset.univ.val.bind (λ i => replicate (D.ἠ.get i).2.length i)
lemma ὐ : C.length = D.ἠ.length + D.὏.card := by
  have j := ϫ D.ἠ
  have k : D.὏.card = (D.ἠ.map (λ p => p.2.length)).sum := by
    simp only [὏,card_bind,ᾇ,card_replicate]
    change ∑ i : ᾋ D.ἠ.length, (D.ἠ.get i).2.length = _
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) (by simp)
  rw [k,←j]
  simpa [ἠ,Ä] using D.length_eq
noncomputable def ὑ (sub : J ⊆ Á C) : ᾋ D.ἠ.length ≃ J := by
  let f : ᾋ D.ἠ.length → J := λ i =>
    ⟨(D.ἠ.get i).1,(D.Ἷ _ (D.ἠ.get_mem i)).1⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    have k := (Δ (B := D.ἠ) D.simple).injective_get
    have eq := ὥ Subtype.val h
    have H := k (a₁ := i.cast ((List.length_map ὤ).symm)) (a₂ := j.cast ((List.length_map ὤ).symm))
    have eq' := H (by simpa [List.get_eq_getElem] using (show (D.ἠ.get i).1 = (D.ἠ.get j).1 from eq))
    exact Fin.ext (ὥ (λ t : ᾋ (D.ἠ.map ὤ).length => t.val) eq')
  · intro x
    obtain ⟨x,h⟩ := x
    rw [← D.Ὅ sub,὿,ᾀ] at h
    obtain ⟨p,h,e⟩ := h
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    exact ⟨i,Subtype.ext e⟩
end Ê
lemma Ť {n} {A B : Ì n}
    (D : Ê A (Á A ∩ Á B))
    (E : Ê B (Á A ∩ Á B)) :
    (D.Ὁ ++ E.Ὁ).Nodup := by
  rw [ά]
  refine ⟨D.Ὂ,E.Ὂ,?_⟩
  rintro x hx y hy rfl
  have h := D.Ὃ x hx
  exact h.2 (Finset.mem_inter.mpr ⟨h.1,(E.Ὃ x hy).1⟩)
lemma Ţ {n} (A B : Ì n)
    (K : 2 ≤ (Á A ∩ Á B).card) (gap : A.length + 2 ≤ B.length) :
    let J := Á A ∩ Á B
    ∃ (s : ℕ) (_ : Nonempty (ᾋ s)) (D : Ê A J) (E : Ê B J)
      (d : D.ἠ.length = s+1) (e : E.ἠ.length = s+1)
      (k : ὚ (ᾋ s) ≃ J)
      (H G : ᾋ (s+1) ≃ ὚ (ᾋ s)),
      (∀ i, (k (H (Ὠ d i))).val = (D.ἠ.get i).1) ∧
      (∀ i, (k (G (Ὠ e i))).val = (E.ἠ.get i).1) ∧
      (D.὏.map (Ὠ d)).card + 2 ≤ (E.὏.map (Ὠ e)).card := by
  let J := Á A ∩ Á B
  change 2 ≤ J.card at K
  let s := J.card - 1
  have j : J.card = s+1 := by dsimp [s]; omega
  obtain ⟨x,L⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
  obtain ⟨D,_⟩ := č A (J := J) ὼ L
  obtain ⟨E,_⟩ := č B (J := J) ύ L
  have d := (D.὎ ὼ).trans j
  have e := (E.὎ ύ).trans j
  let w : J ≃ ὚ (ᾋ s) := (Fintype.equivFinOfCardEq (by simpa using j)).trans (finSuccEquiv s)
  let H := ((finCongr d.symm).trans (D.ὑ ὼ)).trans w
  let G := ((finCongr e.symm).trans (E.ὑ ύ)).trans w
  refine ⟨s,⟨⟨0,by omega⟩⟩,D,E,d,e,w.symm,H,G,?_,?_,?_⟩
  · intro i; simp [H,Ê.ὑ]
  · intro i; simp [G,Ê.ὑ]
  · simp only [card_map]
    have := D.ὐ
    have := E.ὐ
    omega
end
def â {n} (e : ὢ (ᾋ n)) (C : Ì n) : Ì n :=
  let f := (Iso.completeGraph e).toHom
  ⟨e C.base, C.walk.map f, C.isCycle.map (f := f) e.injective⟩
lemma ĝ {n} (e : ὢ (ᾋ n)) (C : Ì n) :
    (â e C).edges = C.edges.map (Sym2.map e) := by
  apply Walk.edges_map
lemma ċ {n} (e : ὢ (ᾋ n)) (C : Ì n) :
    (â e C).walk.support = C.walk.support.map e := by
  apply Walk.support_map
lemma ē {n} (e : ὢ (ᾋ n)) (C : Ì n) :
    (â e C).length = C.length := by
  apply Walk.length_map
lemma Ē {n} (P : Ë (ᾋ n)) (A B : Ì n)
    (H : Ö (A ::ₘ B ::ₘ P)) (u v : ᾋ n)
    (G : u ∈ A.walk.support) (D : v ∉ A.walk.support)
    (j : s(u,v) ∈ B.edges) (z : 4 ≤ B.length) :
    Ô n ((A.length+1) ::ₘ (B.length-1) ::ₘ lengths P) ∨
    ∃ Q : Ë (ᾋ n), lengths Q = lengths P ∧
      Ö (â (Equiv.swap u v) A ::ₘ B ::ₘ Q) := by
  obtain ⟨C,full,h⟩ | ⟨Q,h,full⟩ := Ō P A B
    ((Í _).mp H) u v G D j z
  · exact Or.inl ⟨C,(Í _).mpr full,h⟩
  · refine Or.inr ⟨Q,h,(Í _).mpr ?_⟩
    convert full using 1
    simp only [Â,cons_bind,ĝ,← Multiset.map_coe]
    abel
section
variable {V : Type*}
lemma Ϭ (S : ὘ (V × ὘ V)) :
    (Ä S).Perm (S.map ὤ ++ S.flatMap Prod.snd) := by
  induction S with
  | nil => rfl
  | cons p S j =>
    simp only [Ä,List.flatMap_cons,List.cons_append,ᾉ] at j ⊢
    apply List.Perm.cons
    exact (j.append_left p.2).trans (by
      rw [←List.append_assoc,←List.append_assoc]
      exact List.perm_append_comm.append_right _)
lemma τ {n} {C : Ì n} {J B : ὗ (ᾋ n)} (D : Ê C J)
    (S : ὘ (ᾋ n × ὘ (ᾋ n))) (k : Ä S = Ä D.ἠ)
    (z : (S.map ὤ).toFinset = B) :
    ∃ E : Ê C B, E.ἠ = S := by
  have simple : (Ä S).Nodup := k ▸ D.simple
  have A := ά.mp ((Ϭ S).nodup_iff.mp simple)
  have Ἷ (p) (G : p ∈ S) : p.1 ∈ B ∧ ∀ x ∈ p.2, x ∉ B := by
    constructor
    · rw [←z]; exact ὿.mpr (ᾀ.mpr ⟨p,G,rfl⟩)
    · intro x H h
      rw [←z,὿] at h
      exact A.2.2 x h x (ᾂ.mpr ⟨p,G,H⟩) rfl
  cases S with
  | nil => change [] = D.first :: _ at k; cases k
  | cons p S =>
    have eq : p.1 :: (p.2 ++ Ä S) = D.first :: (D.ἡ ++ Ä D.Ἶ) := k
    obtain ⟨first,tail⟩ := List.cons.inj eq
    refine ⟨⟨p.1,p.2,S,(Ἷ _ (List.mem_cons_self ..)).1,Ἷ,simple,?_,?_,?_⟩,?_⟩
    · intro x; rw [eq]; exact D.ἣ x
    · rw [first,tail]; exact D.ἤ
    · rw [tail]; exact D.length_eq
    · cases p; rfl
def Ā {V W : Type*} (f : V → W) (p : V × ὘ V) := (f p.1,p.2.map f)
lemma Ů {V W : Type*} (f : V → W) (S : ὘ (V × ὘ V)) :
    Ä (S.map (Ā f)) = (Ä S).map f := by
  induction S with
  | nil => rfl
  | cons p S g =>
    simp only [Ä,ᾉ,List.flatMap_cons,List.map_append,ᾉ,
      List.cons_append,Ā] at g ⊢
    rw [g]
lemma Ň {n} {C : Ì n} {J : ὗ (ᾋ n)} (D : Ê C J)
    (e : ὢ (ᾋ n)) :
    ∃ E : Ê (â e C) (J.map e.toEmbedding),
      E.ἠ = D.ἠ.map (Ā e) := by
  let R := D.Ἶ.map (Ā e)
  have tail : D.ἡ.map e ++ Ä R = (D.ἡ ++ Ä D.Ἶ).map e := by
    rw [List.map_append,←Ů]
  have z (x : ᾋ n) :
      x ∈ Á (â e C) ↔ e.symm x ∈ Á C := by
    change x ∈ (â e C).walk.support.tail.toFinset ↔ _
    rw [ċ,←List.map_tail]
    simp only [Á,὿,ᾀ]
    constructor
    · rintro ⟨y,A,rfl⟩; simpa using A
    · intro h; exact ⟨e.symm x,h,e.apply_symm_apply x⟩
  have Ἷ (p) (K : p ∈ D.ἠ.map (Ā e)) :
      p.1 ∈ J.map e.toEmbedding ∧ ∀ x ∈ p.2, x ∉ J.map e.toEmbedding := by
    obtain ⟨q,H,rfl⟩ := ᾀ.mp K
    have h := D.Ἷ q H
    refine ⟨Finset.mem_map.mpr ⟨_,h.1,rfl⟩,?_⟩
    intro x B P
    obtain ⟨y,A,rfl⟩ := ᾀ.mp B
    obtain ⟨w,G,N⟩ := Finset.mem_map.mp P
    exact (h.2 y A) (e.injective N ▸ G)
  refine ⟨⟨e D.first,D.ἡ.map e,R,Finset.mem_map.mpr ⟨_,D.ἢ,rfl⟩,Ἷ,?_,?_,?_,?_⟩,rfl⟩
  · rw [tail]; exact D.simple.map e.injective
  · intro x; rw [tail,z,←D.ἣ]
    change x ∈ (D.first :: (D.ἡ ++ Ä D.Ἶ)).map e ↔ _
    rw [ᾀ]
    constructor
    · rintro ⟨y,A,rfl⟩; simpa using A
    · intro h; exact ⟨_,h,e.apply_symm_apply x⟩
  · rw [ĝ,←Multiset.map_coe,D.ἤ,ä,tail]
  · rw [ē,tail,List.length_map,D.length_eq]
end
section
variable {V : Type*}
def È : ℕ → ὘ (V × ὘ V) → ὖ ℕ
  | _, [] => 0
  | k, p :: S => replicate p.2.length k + È (k+1) S
lemma Ξ (k : ℕ) (X Y : ὘ (V × ὘ V)) :
    È k (X ++ Y) = È k X + È (k+X.length) Y := by
  induction X generalizing k with
  | nil => simp [È]
  | cons p X f => simp [È,f,add_assoc,add_comm 1]
lemma ŏ (k : ℕ) (X Y : ὘ (V × ὘ V)) (p u v : V) (L M : ὘ V) :
    let j := X ++ (p,L) :: (u,v::M) :: Y
    let q := X ++ (p,L++[u]) :: (v,M) :: Y
    (k+X.length) ::ₘ È k j = (k+X.length+1) ::ₘ È k q := by
  intro j q
  simp [j,q,Ξ,È,replicate_succ,←singleton_add,
    add_comm,add_assoc,add_left_comm]
lemma Ń (k : ℕ) (S : ὘ (V × ὘ V)) (i : ℕ) (A : i < S.length) :
    (È k S).count (k+i) = S[i].2.length := by
  have q (j m : ℕ) (h : j < m) (R : ὘ (V × ὘ V)) :
      (È m R).count j = 0 := by
    induction R generalizing m with
    | nil => simp [È]
    | cons p R x => simp [È,count_replicate,show m ≠ j by omega,x (m+1) (by omega)]
  induction S generalizing k i with
  | nil => simp at A
  | cons p S x =>
    cases i with
    | zero => simp [È,q k (k+1) (by omega)]
    | succ i =>
      have lt : i < S.length := by simpa using A
      have ne : k ≠ k+1+i := by omega
      simpa [È,count_replicate,ne,show k+(i+1) = k+1+i by omega] using
        (show (È (k+1) S).count (k+1+i) = S[i].2.length from x (k+1) i lt)
lemma Ź {W : Type*} (f : V → W) (k : ℕ) (S : ὘ (V × ὘ V)) :
    È k (S.map (λ p => (f p.1,p.2.map f))) = È k S := by
  induction S generalizing k with
  | nil => rfl
  | cons p S j => simp [È,j]
end
section
variable {V : Type*}
lemma ũ {v : V} {S : ὘ (V × ὘ V)} (h : v ∈ S.map ὤ) :
    v ∈ Ä S := by
  obtain ⟨p,d,rfl⟩ := ᾀ.mp h
  exact ᾂ.mpr ⟨p,d,by simp⟩
lemma γ {S : ὘ (V × ὘ V)} {X Y : ὘ (V × ὘ V)}
    {p u v : V} {L M : ὘ V} (old : S = X ++ (p,L) :: (u,v::M) :: Y)
    (C : (Ä S).Nodup) [὜ V] :
    ((X ++ (p,L++[u]) :: (v,M) :: Y).map ὤ) =
      (S.map ὤ).map (Equiv.swap u v) := by
  subst S
  simp only [Ä,List.flatMap_append,List.flatMap_cons,List.cons_append,
    ά,὾,ᾁ,List.mem_append] at C
  have z (x) (B : x ∈ X.map ὤ) : Equiv.swap u v x = x := by
    have h := ũ B
    change x ∈ X.flatMap _ at h
    apply Ὥ <;> grind
  have k (x) (B : x ∈ Y.map ὤ) : Equiv.swap u v x = x := by
    have h := ũ B
    change x ∈ Y.flatMap _ at h
    apply Ὥ <;> grind
  have j {A : ὘ V} (h : ∀ x ∈ A, Equiv.swap u v x = x) :
      A.map (Equiv.swap u v) = A := by
    conv_rhs => rw [← List.map_id A]
    exact List.map_congr_left h
  have D : Equiv.swap u v p = p := by apply Ὥ <;> grind
  simp only [List.map_append,ᾉ,Equiv.swap_apply_left,
    j z,j k,D]
lemma ğ {V : Type*} (x y z : V) (X Y : ὘ V) :
    s(x,y) ∈ À z (X ++ x :: y :: Y) z := by
  rw [á z x z X (y::Y)]
  simp [À]
lemma ϖ {n} (P : Ë (ᾋ n)) (A B : Ì n)
    (S : Ö (A ::ₘ B ::ₘ P)) (R : 4 ≤ B.length)
    {J : ὗ (ᾋ n)} (D : Ê B J)
    (X Y : ὘ (ᾋ n × ὘ (ᾋ n))) (p u v : ᾋ n) (L M : ὘ (ᾋ n))
    (὆ : D.ἠ = X ++ (p,L) :: (u,v::M) :: Y)
    (H : u ∈ A.walk.support) (C : v ∉ A.walk.support) :
    let z := X ++ (p,L++[u]) :: (v,M) :: Y
    Ä z = Ä D.ἠ ∧
    z.map ὤ = (D.ἠ.map ὤ).map (Equiv.swap u v) ∧
    (Ô n ((A.length+1) ::ₘ (B.length-1) ::ₘ lengths P) ∨
      ∃ Q : Ë (ᾋ n), lengths Q = lengths P ∧
        Ö (â (Equiv.swap u v) A ::ₘ B ::ₘ Q)) := by
  intro z
  refine ⟨?_,γ ὆ D.simple,?_⟩
  · simp [z,὆,Ä,List.append_assoc]
  apply Ē P A B S u v H C _ R
  have N := ὥ Ä ὆
  let K := Ä X ++ p :: L
  let G := M ++ Ä Y
  have split : D.first :: (D.ἡ ++ Ä D.Ἶ) = K ++ u :: v :: G := by
    simpa [K,G,Ê.ἠ,Ä,List.append_assoc] using N
  obtain ⟨q,W,eq⟩ := ή (show K ≠ [] by simp [K])
  rw [eq] at split
  have tail := (List.cons.inj split).2
  change s(u,v) ∈ (B.edges : ὖ (Ὑ (ᾋ n)))
  rw [D.ἤ,tail]
  exact ğ u v D.first W G
lemma ű {n} (P : Ë (ᾋ n)) (A B : Ì n)
    (T : Ö (A ::ₘ B ::ₘ P)) (R : 4 ≤ B.length)
    {J : ὗ (ᾋ n)} (D : Ê B J)
    (X Y : ὘ (ᾋ n × ὘ (ᾋ n))) (p u v : ᾋ n) (L M : ὘ (ᾋ n))
    (὆ : D.ἠ = X ++ (p,L++[v]) :: (u,M) :: Y)
    (K : u ∈ A.walk.support) (G : v ∉ A.walk.support) :
    let z := X ++ (p,L) :: (v,u::M) :: Y
    Ä z = Ä D.ἠ ∧
    z.map ὤ = (D.ἠ.map ὤ).map (Equiv.swap u v) ∧
    (Ô n ((A.length+1) ::ₘ (B.length-1) ::ₘ lengths P) ∨
      ∃ Q : Ë (ᾋ n), lengths Q = lengths P ∧
        Ö (â (Equiv.swap u v) A ::ₘ B ::ₘ Q)) := by
  intro z
  have C : Ä z = Ä D.ἠ := by
    simp [z,὆,Ä,List.append_assoc]
  refine ⟨C,?_,?_⟩
  · have eq := γ (S := z) (X := X) (Y := Y) (p := p) (u := v) (v := u)
      (L := L) (M := M) rfl (C ▸ D.simple)
    rw [←὆,Equiv.swap_comm v u] at eq
    rw [eq,ᾈ]
    simp
  apply Ē P A B T u v K G _ R
  let N := Ä X ++ p :: L
  let H := M ++ Ä Y
  have split : D.first :: (D.ἡ ++ Ä D.Ἶ) = N ++ v :: u :: H := by
    simpa [z,N,H,Ê.ἠ,Ä,List.append_assoc] using C.symm
  obtain ⟨q,W,eq⟩ := ή (show N ≠ [] by simp [N])
  rw [eq] at split
  change s(u,v) ∈ (B.edges : ὖ (Ὑ (ᾋ n)))
  rw [D.ἤ,(List.cons.inj split).2,Ὣ]
  exact ğ v u D.first W H
end
section
structure õ {n : ℕ} (H K : ὘ (ᾋ n)) (a b : ℕ) (r red blue : ὖ ℕ) where
  ὁ : Ì n
  ὂ : Ì n
  Ἤ : Ë (ᾋ n)
  full : Ö (ὁ ::ₘ ὂ ::ₘ Ἤ)
  ἥ : ὁ.length = a
  ἦ : ὂ.length = b
  ἧ : lengths Ἤ = r
  D : Ê ὁ (Á ὁ ∩ Á ὂ)
  E : Ê ὂ (Á ὁ ∩ Á ὂ)
  labels : ὢ (ᾋ n)
  Ἠ : D.ἠ.map ὤ = H.map labels
  Ἡ : E.ἠ.map ὤ = K.map labels
  Ἢ : È 0 D.ἠ = red
  Ἣ : È 0 E.ἠ = blue
lemma ć {n} (A : Ì n) (v : ᾋ n) :
    v ∈ Á A ↔ v ∈ A.walk.support := by
  simp only [Á,὿]
  constructor
  · exact έ
  · intro h
    rw [← A.walk.cons_tail_support,ᾁ] at h
    rcases h with rfl|h
    · rw [← A.walk.support_tail_of_not_nil A.isCycle.not_nil]
      exact A.walk.tail.end_mem_support
    · exact h
lemma ø {n} {A : Ì n} {J c : ὗ (ᾋ n)}
    (h : J = c) (D : Ê A J) : (h ▸ D : Ê A c).ἠ = D.ἠ := by
  subst c; rfl
lemma ο {n} (A B : Ì n) (u v : ᾋ n)
    (D : u ∈ Á B) (C : v ∈ Á B) :
    (Á A ∩ Á B).map (Equiv.swap u v).toEmbedding =
      Á (â (Equiv.swap u v) A) ∩ Á B := by
  let e := Equiv.swap u v
  have j (x) : e x ∈ Á B ↔ x ∈ Á B := by
    by_cases h : x = u
    · subst x; simp [e,D,C]
    by_cases G : x = v
    · subst x; simp [e,D,C]
    simp [e,Ὥ h G]
  ext x
  simp only [Finset.mem_map,Finset.mem_inter,Equiv.coe_toEmbedding]
  rw [ć (â _ A),ċ,ᾀ]
  constructor
  · rintro ⟨x,⟨z,k⟩,rfl⟩
    exact ⟨⟨x,(ć A x).mp z,rfl⟩,(j x).mpr k⟩
  · rintro ⟨⟨x,z,rfl⟩,k⟩
    exact ⟨x,⟨(ć A x).mpr z,(j x).mp k⟩,rfl⟩
namespace õ
variable {n a b} {H K : ὘ (ᾋ n)} {r red blue : ὖ ℕ}
variable (W : õ H K a b r red blue)
lemma ὒ (u v : ᾋ n) (S : ὘ (ᾋ n × ὘ (ᾋ n)))
    (M : u ∈ Á W.ὂ) (L : v ∈ Á W.ὂ)
    (A : Ä S = Ä W.E.ἠ)
    (j : S.map ὤ = (W.E.ἠ.map ὤ).map (Equiv.swap u v))
    (Q : Ë (ᾋ n)) (C : lengths Q = lengths W.Ἤ)
    (P : Ö (â (Equiv.swap u v) W.ὁ ::ₘ W.ὂ ::ₘ Q)) :
    Nonempty (õ H K a b r red (È 0 S)) := by
  let e := Equiv.swap u v
  let J := Á W.ὁ ∩ Á W.ὂ
  have z := ο W.ὁ W.ὂ u v M L
  have k : (S.map ὤ).toFinset = J.map e.toEmbedding := by
    have B : (W.E.ἠ.map ὤ).toFinset = J := W.E.Ὅ ύ
    rw [j,←B]
    ext x
    simp only [὿,ᾀ,Finset.mem_map,Equiv.coe_toEmbedding]
    rfl
  obtain ⟨D,d⟩ := Ň W.D e
  obtain ⟨E,G⟩ := τ W.E S A k
  change J.map e.toEmbedding = _ at z
  refine ⟨⟨_,_,Q,P,(ē e _).trans W.ἥ,W.ἦ,C.trans W.ἧ,
    z ▸ D,z ▸ E,W.labels.trans e,?_,?_,?_,by rw [ø,G]⟩⟩
  · rw [ø,d,ᾈ]
    change W.D.ἠ.map (e ∘ ὤ) = _
    rw [←ᾈ,W.Ἠ,ᾈ]
    rfl
  · rw [ø,G,j,W.Ἡ,ᾈ]; rfl
  · rw [ø,d]; exact (Ź e 0 W.D.ἠ).trans W.Ἢ
lemma ὓ (q : ᾋ n × ὘ (ᾋ n)) (mem : q ∈ W.E.ἠ) :
    (q.1 ∈ W.ὁ.walk.support ∧ q.1 ∈ Á W.ὂ) ∧
      ∀ v ∈ q.2, v ∉ W.ὁ.walk.support ∧ v ∈ Á W.ὂ := by
  have h := W.E.Ἷ q mem
  have m := Finset.mem_inter.mp h.1
  refine ⟨⟨(ć ..).mp m.1,m.2⟩,?_⟩
  intro v g
  have d := (W.E.ἣ v).mp (show v ∈ Ä W.E.ἠ from
    ᾂ.mpr ⟨q,mem,by simp [g]⟩)
  exact ⟨λ j => (h.2 v g) (Finset.mem_inter.mpr ⟨(ć ..).mpr j,d⟩),d⟩
lemma ὔ {α : Type*} (S : ὘ α) (i : ℕ) (j : i+1 < S.length) :
    ∃ X p q Y, S = X ++ p :: q :: Y ∧ X.length = i := by
  refine ⟨S.take i,S[i],S[i+1],S.drop (i+2),?_,by simp; omega⟩
  calc S = S.take i ++ S.drop i := (List.take_append_drop i S).symm
       _ = _ := by rw [List.drop_eq_getElem_cons (show i < S.length by omega), List.drop_eq_getElem_cons j]
lemma ὕ {i j : ℕ} {Z : ὖ ℕ} (W : õ H K a b r red (i ::ₘ Z))
    (adj : i+1=j ∨ j+1=i) (hi : i < K.length) (hj : j < K.length) (lb : 4 ≤ b) :
    Ô n ((a+1) ::ₘ (b-1) ::ₘ r) ∨ Nonempty (õ H K a b r red (j ::ₘ Z)) := by
  have lenB := W.ἦ
  have size : W.E.ἠ.length = K.length := by simpa using ὥ List.length W.Ἡ
  have ᾍ := Ń 0 W.E.ἠ i (by omega)
  simp only [zero_add,W.Ἣ,count_cons_self] at ᾍ
  have pos : 0 < W.E.ἠ[i].2.length := by omega
  have ὇ (u v) (ᾏ : u ∈ Á W.ὂ) (ᾎ : v ∈ Á W.ὂ)
      (S : ὘ (ᾋ n × ὘ (ᾋ n))) (A : Ä S = Ä W.E.ἠ)
      (k : S.map ὤ = (W.E.ἠ.map ὤ).map (Equiv.swap u v))
      (C : i ::ₘ È 0 S = j ::ₘ È 0 W.E.ἠ)
      (D : Ô n ((W.ὁ.length+1) ::ₘ (W.ὂ.length-1) ::ₘ lengths W.Ἤ) ∨
        ∃ Q, lengths Q = lengths W.Ἤ ∧
          Ö (â (Equiv.swap u v) W.ὁ ::ₘ W.ὂ ::ₘ Q)) :
      Ô n ((a+1) ::ₘ (b-1) ::ₘ r) ∨ Nonempty (õ H K a b r red (j ::ₘ Z)) := by
    rcases D with U|⟨Q,ᾌ,ᾐ⟩
    · exact Or.inl (by simpa [W.ἥ,W.ἦ,W.ἧ] using U)
    rw [W.Ἣ,cons_swap j i,cons_inj_right] at C
    rw [←C]
    exact Or.inr (W.ὒ u v S ᾏ ᾎ A k Q ᾌ ᾐ)
  rcases adj with rfl|rfl
  · obtain ⟨X,⟨p,L⟩,⟨u,M⟩,Y,὆,sx⟩ := ὔ W.E.ἠ i (by omega)
    have P : 0 < L.length := by
      simpa [὆,←sx,List.getElem_append_right] using pos
    obtain ⟨v,V,eq⟩ := ή (show L.reverse ≠ [] by simp; rintro rfl; simp at P)
    have leq : L = V.reverse ++ [v] := by simpa using ὥ List.reverse eq
    subst L
    have T := (W.ὓ (u,M) (by simp [὆])).1
    have R := (W.ὓ (p,V.reverse ++ [v]) (by simp [὆])).2 v (by simp)
    obtain ⟨A,k,G⟩ := ű W.Ἤ W.ὁ W.ὂ W.full
      (by omega) W.E X Y p u v V.reverse M ὆ T.1 R.1
    apply ὇ u v T.2 R.2 _ A k _ G
    simpa [zero_add,sx,὆] using ŏ 0 X Y p v u V.reverse M
  · obtain ⟨X,⟨p,L⟩,⟨u,M⟩,Y,὆,sx⟩ := ὔ W.E.ἠ j (by omega)
    have J : 0 < M.length := by simpa [὆,←sx,List.getElem_append_right] using pos
    obtain ⟨v,M,rfl⟩ := ή (show M ≠ [] by rintro rfl; simp at J)
    have T := (W.ὓ (u,v::M) (by simp [὆])).1
    have R := (W.ὓ (u,v::M) (by simp [὆])).2 v (by simp)
    obtain ⟨A,k,G⟩ := ϖ W.Ἤ W.ὁ W.ὂ W.full
      (by omega) W.E X Y p u v L M ὆ T.1 R.1
    apply ὇ u v T.2 R.2 _ A k _ G
    simpa [zero_add,sx,὆] using (ŏ 0 X Y p u v L M).symm
end õ
end
section
variable {s : ℕ}
def É {D : Type*} [὜ D] (T : ὗ D) (h : Ὓ) : ὗ (D ⊕ Ὓ) :=
  insert (.inr h) (T.map Function.Embedding.inl)
lemma Ν {D : Type*} [Ὕ D] [὜ D] (T : ὗ D) :
    Finset.univ \ É T true = É Tᶜ false := by
  ext i; cases i with
  | inl e => simp [É]
  | inr b => cases b <;> simp [É]
lemma Β {D V : Type*} [὜ D] [὜ V]
    (T : ὗ D) (b : Ὓ) (l r : D ⊕ Ὓ → V) :
    Õ (É T b) l r =
      {l (.inr b),r (.inr b)} + Õ T (l ∘ Sum.inl) (r ∘ Sum.inl) := by
  simp [Õ,É,Finset.sum_map]
lemma ĭ {V : Type*} [὜ V]
    (x y : ᾋ s ⊕ ᾋ s → ὚ (ᾋ s)) (f : ὚ (ᾋ s) → V)
    (A C : Ὓ → ὚ (ᾋ s)) (T : ὗ (ᾋ s ⊕ ᾋ s)) (b : Ὓ)
    (h : Ó x y T) :
    let l := f ∘ ὦ x A
    let r := f ∘ ὦ y C
    ∃ e₀ ∈ É T b, ∀ e ∈ É T b,
      ὣ (λ u v => ∃ i ∈ É T b, l i = u ∧ r i = v) (l e₀) (l e) := by
  intro l r
  let rel := λ u v => ∃ i ∈ É T b, l i = u ∧ r i = v
  have g (a d) (q : ὣ (λ u v => ∃ i ∈ T, x i = u ∧ y i = v) a d) :
      ὣ rel (f a) (f d) := by
    induction q with
    | rel u v k =>
      obtain ⟨i,mem,rfl,rfl⟩ := k
      exact .rel _ _ ⟨.inl i,by simp [É,mem],rfl,rfl⟩
    | refl => exact .refl _
    | symm _ _ _ z => exact .symm _ _ z
    | trans _ _ _ _ _ z B => exact .trans _ _ _ z B
  refine ⟨.inr b,Finset.mem_insert_self ..,λ e _ => ?_⟩
  exact .trans _ _ _ (.symm _ _ (g _ _ (h (A b)))) (g _ _ (h (ὦ x A e)))
lemma ň {V : Type*} [Ὕ V] [὜ V]
    (x y : ᾋ s ⊕ ᾋ s → ὚ (ᾋ s)) (f : ὚ (ᾋ s) → V)
    (S R : Ὓ → ὚ (ᾋ s)) (T k : ὗ (ᾋ s ⊕ ᾋ s))
    (degree : Ç x y T = Ç x y k)
    (H : Ó x y T) (A : Ó x y Tᶜ)
    (L : (ᾋ s ⊕ ᾋ s) ⊕ Ὓ → ὘ V) (J : ὖ V) (Q : J.Nodup)
    (P : Ë V) :
    let l := f ∘ ὦ x S
    let r := f ∘ ὦ y R
    let U := É T true
    Õ Finset.univ l r = (J+J)+(J+J) →
    Õ (É k true) l r = J+J →
    (à Finset.univ L).Nodup → Disjoint J (à Finset.univ L) →
    Â P + Ý Finset.univ l r L ∈ Æ V →
    ∃ C : Ë V, Â C ∈ Æ V ∧ C.map ὡ =
      (∑ e ∈ U, ((L e).length+1)) ::ₘ (∑ e ∈ É Tᶜ false, ((L e).length+1)) ::ₘ
        P.map ὡ := by
  intro l r U z K M E full
  have q : Õ U l r = J+J := by
    rw [←K,Β,Β]
    exact ὥ (_ + ·) (Ε x y f T k degree)
  have G : Finset.univ \ U = É Tᶜ false := Ν T
  rw [←G]
  apply ļ Finset.univ U (Finset.subset_univ _) l r L J Q
    z q M E P full
  intro W h
  simp [G] at h
  rcases h with rfl|rfl
  · exact ĭ x y f S R T true H
  · exact ĭ x y f S R Tᶜ false A
end
section
variable {s : ℕ}
abbrev ŝ (s : ℕ) := (ᾋ s ⊕ ᾋ s) ⊕ Ὓ
def ë {α : Type*} (A B : ᾋ (s+1) → α) : ŝ s → α
  | .inl (.inl i) => A i.castSucc
  | .inl (.inr i) => B i.castSucc
  | .inr false => A (ὧ s)
  | .inr true => B (ὧ s)
lemma đ {α : Type*} [AddCommMonoid α] (A B : ᾋ (s+1) → α) :
    (∑ e, ë A B e) = (∑ i, A i) + ∑ i, B i := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool,
    Fin.sum_univ_castSucc A,Fin.sum_univ_castSucc B]
  simp only [ë]
  abel
lemma Ϥ (T : ὗ (ᾋ s ⊕ ᾋ s)) (R B : ᾋ (s+1) → ℕ) :
    ∑ e ∈ É T true, ë R B e =
      (∑ i ∈ å T Sum.inl, R i) +
        ∑ i ∈ insert (ὧ s) (å T Sum.inr), B i := by
  have z : ὧ s ∉ å T Sum.inr := by
    rintro h
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
    exact Fin.castSucc_ne_last i e
  rw [ὸ z]
  have k : (Sum.inr true : ŝ s) ∉ T.map Function.Embedding.inl := by simp
  simp only [å,Finset.sum_image (λ a _ b _ h => Fin.castSucc_injective _ h),
    É,ὸ k,Finset.sum_map,Function.Embedding.inl_apply,
    ὺ]
  have split : (∑ e ∈ T, ë R B (.inl e)) =
      (∑ i : ᾋ s, if Sum.inl i ∈ T then R i.castSucc else 0) +
       ∑ i : ᾋ s, if Sum.inr i ∈ T then B i.castSucc else 0 := by
    rw [←ὺ,←ὺ]
    have eq : T = (Finset.univ.filter (λ e : ᾋ s ⊕ ᾋ s => e ∈ T)) := by ext; simp
    conv_lhs => rw [eq,ὺ,Fintype.sum_sum_type]
    simp [ὺ,ë]
  rw [split]
  change B _ + _ = _
  abel
lemma ĳ (T : ὗ (ᾋ s ⊕ ᾋ s))
    (k j : ὖ (ᾋ (s+1))) :
    ∑ e ∈ É T true, ë (λ i => k.count i) (λ i => j.count i) e =
      (k.filter (· ∈ å T Sum.inl)).card +
      (j.filter (· ∈ insert (ὧ s) (å T Sum.inr))).card := by
  rw [Ϥ]
  have count (U : ὗ (ᾋ (s+1))) (Z : ὖ (ᾋ (s+1))) :
      ∑ i ∈ U, Z.count i = (Z.filter (· ∈ U)).card := by
    induction Z using ὰ with
    | empty => simp
    | cons v Z q =>
      by_cases h : v ∈ U <;> simp [count_cons,ό,q,h]
  rw [count,count]
end
section
variable {s : ℕ} {V : Type*} [὜ V] [Ὕ V]
lemma ϲ {α β : Type*} (f : α → β) (A B : ᾋ (s+1) → α) (e : ŝ s) :
    f (ë A B e) = ë (f ∘ A) (f ∘ B) e := by
  rcases e with (i|i)|b
  · rfl
  · rfl
  · cases b <;> rfl
lemma Ϲ {α : Type*} [AddCommMonoid α] (B : ᾋ (s+1) → α) (A : ᾋ (s+1) → α) :
    ∑ e ∈ É (Finset.univ.map (Ὢ (α := ᾋ s) (β := ᾋ s))) true,
      ë A B e = ∑ i, B i := by
  let T := Finset.univ.map (Ὢ (α := ᾋ s) (β := ᾋ s))
  have j : (Sum.inr true : ŝ s) ∉ T.map Function.Embedding.inl := by simp
  change ∑ e ∈ É T true, _ = _
  rw [É,ὸ j,Finset.sum_map,Fin.sum_univ_castSucc B]
  unfold T
  rw [Finset.sum_map]
  simp [ë,add_comm]
lemma ζ (A B : ᾋ (s+1) ≃ ὚ (ᾋ s)) (f : ὚ (ᾋ s) → V)
    (Q K : ὖ (ᾋ (s+1))) (R S : ᾋ (s+1) → ὘ V)
    (Y : ∀ i, (R i).length = Q.count i) (X : ∀ i, (S i).length = K.count i)
    (J : ὖ V) (ᾜ : J.Nodup)
    (ᾡ : (∑ i, ({f (A i),f (A (Ὡ _ i))} : ὖ V)) = J+J)
    (ᾟ : (∑ i, ({f (B i),f (B (Ὡ _ i))} : ὖ V)) = J+J)
    (ᾖ : ((∑ i, (R i : ὖ V)) + ∑ i, (S i : ὖ V)).Nodup)
    (ᾗ : Disjoint J ((∑ i, (R i : ὖ V)) + ∑ i, (S i : ὖ V)))
    (P : Ë V)
    (full : Â P + ((∑ i, À (f (A i)) (R i) (f (A (Ὡ _ i)))) +
      ∑ i, À (f (B i)) (S i) (f (B (Ὡ _ i)))) ∈ Æ V) :
    let x : ᾋ s ⊕ ᾋ s → ὚ (ᾋ s) := ὦ (λ i => A i.castSucc) (λ i => B i.castSucc)
    let y : ᾋ s ⊕ ᾋ s → ὚ (ᾋ s) := ὦ (λ i => A i.succ) (λ i => B i.succ)
    let G := Finset.univ.map (Ὢ (α := ᾋ s) (β := ᾋ s))
    ∀ T, Ç x y T = Ç x y G →
      Ó x y T → Ó x y Tᶜ →
      (Q.filter (· ∈ å T Sum.inl)).card +
        (K.filter (· ∈ insert (ὧ s) (å T Sum.inr))).card = Q.card+1 →
      ∃ C : Ë V, Â C ∈ Æ V ∧ C.map ὡ =
        ((s+1)+Q.card+1) ::ₘ ((s+1)+K.card-1) ::ₘ P.map ὡ := by
  intro x y G T degree ᾙ ᾕ ᾐ
  let ᾞ := λ b : Ὓ => if b then B (ὧ s) else A (ὧ s)
  let ᾝ := λ b : Ὓ => if b then B 0 else A 0
  let l := f ∘ ὦ x ᾞ
  let r := f ∘ ὦ y ᾝ
  let L := ë R S
  let ᾍ := λ i => ({f (A i),f (A (Ὡ _ i))} : ὖ V)
  let ᾌ := λ i => ({f (B i),f (B (Ὡ _ i))} : ὖ V)
  have H {α} (g : V → ὘ V → V → α) (i : ŝ s) :
      g (l i) (L i) (r i) = ë (λ i => g (f (A i)) (R i) (f (A (Ὡ _ i))))
        (λ i => g (f (B i)) (S i) (f (B (Ὡ _ i)))) i := by
    rcases i with (i|i)|b
    · change _ = g _ _ (f (A (Ὡ _ i.castSucc)))
      rw [show Ὡ (s+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]; rfl
    · change _ = g _ _ (f (B (Ὡ _ i.castSucc)))
      rw [show Ὡ (s+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]; rfl
    · cases b <;> simp [l,r,x,y,ᾞ,ᾝ,L,ë]
  have ᾓ (i) : ({l i,r i} : ὖ V) = ë ᾍ ᾌ i :=
    H (λ a _ b => ({a,b} : ὖ V)) i
  have ᾎ : Õ Finset.univ l r = (J+J)+(J+J) := by
    simp only [Õ,ᾓ,đ,ᾡ,ᾟ,ᾍ,ᾌ]
  have W : Õ (É G true) l r = J+J := by
    simp only [Õ,ᾓ,G,Ϲ]; exact ᾟ
  have ᾒ : à Finset.univ L = (∑ i, (R i : ὖ V)) + ∑ i, (S i : ὖ V) := by
    simp only [à,L,ϲ (λ q : ὘ V => (q : ὖ V)),đ,ᾇ]
  have ᾏ : Â P + Ý Finset.univ l r L ∈ Æ V := by
    simp only [Ý,H À,đ]; exact full
  obtain ⟨C,ᾠ,ᾘ⟩ := ň x y f ᾞ ᾝ T G degree ᾙ ᾕ
    L J ᾜ P ᾎ W (ᾒ ▸ ᾖ) (ᾒ ▸ ᾗ) ᾏ
  have ᾔ : (É T true).card = s+1 := by
    have h := ñ x y T
    rw [degree,ñ] at h
    simp [G] at h
    simp [É,h]
  have ᾑ (i) : (L i).length = ë (λ i => Q.count i) (λ i => K.count i) i := by
    rcases i with (i|i)|b
    · exact Y _
    · exact X _
    · cases b
      · exact Y _
      · exact X _
  have U (Z : ὖ (ᾋ (s+1))) : (∑ i, Z.count i) = Z.card :=
    Multiset.sum_count_eq_card (λ i _ => Finset.mem_univ i)
  have first : (∑ e ∈ É T true, ((L e).length+1)) = (s+1)+Q.card+1 := by
    simp only [ό,ᾑ,ĳ,ᾐ,Finset.sum_const,
      nsmul_eq_mul,mul_one,ᾔ,Nat.cast_id]
    omega
  have all : (∑ e, ((L e).length+1)) = (s+1+Q.card)+(s+1+K.card) := by
    simp only [ό,ᾑ,đ,Finset.sum_const,Finset.card_univ,
      Fintype.card_sum,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,mul_one,
      U,ŝ,Nat.cast_id]
    omega
  have ᾛ : Finset.univ \ É T true = É Tᶜ false := by
    ext i; rcases i with i|b
    · simp [É]
    · cases b <;> simp [É]
  have ᾚ := Finset.sum_sdiff (s₁ := É T true) (s₂ := Finset.univ)
    (f := λ e => (L e).length+1) (Finset.subset_univ _)
  rw [ᾛ,first,all] at ᾚ
  refine ⟨C,ᾠ,?_⟩
  rw [ᾘ,first,show (∑ e ∈ É Tᶜ false, ((L e).length+1)) = (s+1)+K.card-1 by omega]
end
namespace Ê
variable {n s : ℕ} {C : Ì n} {J : ὗ (ᾋ n)} (D : Ê C J)
def ὆ (h : D.ἠ.length = s+1) (i : ᾋ (s+1)) : ᾋ n × ὘ (ᾋ n) :=
  D.ἠ.get (Ὠ h.symm i)
lemma ἷ (h : D.ἠ.length = s+1) : List.ofFn (D.὆ h) = D.ἠ := by
  apply List.ext_getElem (by simp [h])
  intro i hi hi'
  rw [List.getElem_ofFn]; rfl
lemma Ἰ (h : D.ἠ.length = s+1) :
    (C.edges : ὖ _) = ∑ i, À (D.὆ h i).1 (D.὆ h i).2
      (D.὆ h (Ὡ (s+1) i)).1 := by
  rw [D.Ὄ,← (finCongr h.symm).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  induction i using Fin.lastCases with
  | last =>
    rw [finRotate_last]
    have none : D.ἠ[s+1]? = none := List.getElem?_eq_none (by omega)
    change (D.ἠ[s+1]?).elim D.first ὤ = _
    rw [none]
    rfl
  | cast i =>
    rw [show Ὡ (s+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
    change (D.ἠ[i.val+1]?).elim D.first ὤ = _
    rw [List.getElem?_eq_getElem (by have := i.isLt; omega)]
    rfl
lemma Ἱ (h : D.ἠ.length = s+1) :
    ∑ i : ᾋ (s+1), ((D.὆ h i).2 : ὖ (ᾋ n)) = (D.Ὁ : ὖ (ᾋ n)) := by
  let ā := λ p : ᾋ n × ὘ (ᾋ n) => (p.2 : ὖ (ᾋ n))
  have j (S : ὘ (ᾋ n × ὘ (ᾋ n))) :
      (S.map ā).sum = (S.flatMap Prod.snd : ὖ (ᾋ n)) := by
    induction S with
    | nil => rfl
    | cons p S k => simp [ā] at k ⊢; rw [k]; rfl
  calc _ = ((List.ofFn (D.὆ h)).map ā).sum := by rw [List.map_ofFn,List.sum_ofFn]; rfl
       _ = _ := by rw [D.ἷ h,j]; rfl
lemma Ἲ {V : Type*} (S : ὘ (V × ὘ V)) (k : ℕ) :
    È k S = ∑ i : ᾋ S.length, replicate (S.get i).2.length (k+i.val) := by
  induction S generalizing k with
  | nil => simp [È]
  | cons p S j =>
    change _ = ∑ i : ᾋ (S.length+1), _
    rw [Fin.sum_univ_succ]
    simp only [È,j,Fin.val_zero,add_zero,List.get_eq_getElem,
      List.getElem_cons_zero,Fin.val_succ,List.getElem_cons_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1; omega
lemma Ἳ (h : D.ἠ.length = s+1) :
    È 0 D.ἠ = (D.὏.map (Ὠ h)).map Fin.val := by
  rw [Ἲ,Multiset.map_map]
  simp only [὏,Multiset.map_bind,Multiset.map_replicate,zero_add,Function.comp_apply,Fin.val_cast]
  rfl
lemma Ἴ (h : D.ἠ.length = s+1) (sub : J ⊆ Á C) :
    (∑ i, ({(D.὆ h i).1,(D.὆ h (Ὡ _ i)).1} : ὖ (ᾋ n))) = J.val+J.val := by
  let F := (finCongr h.symm).trans (D.ὑ sub)
  have first : (∑ i, ({(D.὆ h i).1} : ὖ (ᾋ n))) = J.val := by
    change ∑ i, ({(F i).val} : ὖ (ᾋ n)) = J.val
    rw [F.sum_comp (λ j : J => ({j.val} : ὖ (ᾋ n))),Finset.sum_coe_sort]
    induction J using ώ with
    | empty => simp
    | insert v J k ih => simp [k]
  have pair (i) : ({(D.὆ h i).1,(D.὆ h (Ὡ _ i)).1} : ὖ (ᾋ n)) =
      {(D.὆ h i).1} + {(D.὆ h (Ὡ _ i)).1} := (singleton_add ..).symm
  simp only [pair,ό,Equiv.sum_comp (Ὡ (s+1)) (λ i => ({(D.὆ h i).1} : ὖ _)),first]
lemma Ἵ (h : D.ἠ.length = s+1)
    (Z : ὖ (ᾋ (s+1))) (eq : È 0 D.ἠ = Z.map Fin.val) (i : ᾋ (s+1)) :
    (D.὆ h i).2.length = Z.count i := by
  have c := Ń 0 D.ἠ i.val (by have := i.isLt; omega)
  rw [eq,zero_add,count_map_eq_count' Fin.val Z Fin.val_injective] at c
  exact c.symm
end Ê
lemma ź {n s : ℕ} {U V : Ì n} {I J : ὗ (ᾋ n)}
    (D : Ê U I) (E : Ê V J) (d : D.ἠ.length = s+1)
    (e : E.ἠ.length = s+1) (f : ὢ (ᾋ n))
    (h : E.ἠ.map ὤ = (D.ἠ.map ὤ).map f) (i : ᾋ (s+1)) :
    (E.὆ e i).1 = f (D.὆ d i).1 := by
  have eq := ὥ (λ l : ὘ (ᾋ n) => l[i.val]?) h
  simpa [Ê.὆,List.get_eq_getElem,
    List.getElem?_eq_getElem (show i.val < D.ἠ.length by omega),
    List.getElem?_eq_getElem (show i.val < E.ἠ.length by omega)] using eq
lemma Υ {n} (P : Ë (ᾋ n)) (A B : Ì n)
    (ᾛ : Ö (A ::ₘ B ::ₘ P)) (ᾕ : A.length+2 ≤ B.length)
    (ᾔ : 2 ≤ (Á A ∩ Á B).card) :
    Ô n ((A.length+1) ::ₘ (B.length-1) ::ₘ lengths P) := by
  obtain ⟨s,inst,D,E,d,e,ᾌ,ᾗ,ᾖ,ᾞ,ᾝ,ᾏ⟩ := Ţ A B ᾔ ᾕ
  let G := D.὏.map (Ὠ d)
  let V := E.὏.map (Ὠ e)
  let H := D.ἠ.map ὤ
  let K := E.ἠ.map ὤ
  let R := λ Z : ὖ (ᾋ (s+1)) => Nonempty
    (õ H K A.length B.length (lengths P) (G.map Fin.val) (Z.map Fin.val))
  have X : R V := ⟨⟨A,B,P,ᾛ,rfl,rfl,rfl,D,E,Equiv.refl _,by simp [H],by simp [K],
    D.Ἳ d,E.Ἳ e⟩⟩
  apply ŋ ᾗ ᾖ G V ᾏ _ R X
  · intro i j Z adj ᾜ
    obtain ⟨W⟩ : Nonempty (õ H K A.length B.length (lengths P) (G.map Fin.val)
        (i.val ::ₘ Z.map Fin.val)) := by simpa [R] using ᾜ
    have ᾍ : 4 ≤ B.length := by have := A.isCycle.three_le_length; change 3 ≤ A.length at this; omega
    simpa [R] using W.ὕ adj (by simpa only [K,List.length_map,e] using i.isLt)
      (by simpa only [K,List.length_map,e] using j.isLt) ᾍ
  · intro x y initial T degree ᾐ Y Z ⟨W⟩ S
    let J := Á W.ὁ ∩ Á W.ὂ
    have d' : W.D.ἠ.length = s+1 := by simpa [H,d] using ὥ List.length W.Ἠ
    have e' : W.E.ἠ.length = s+1 := by simpa [K,e] using ὥ List.length W.Ἡ
    let f := λ i => W.labels (ᾌ i).val
    have ᾚ (i) : f (ᾗ i) = (W.D.὆ d' i).1 := by
      rw [ź D W.D d d' W.labels W.Ἠ]
      exact ὥ W.labels (by simpa [Ê.὆] using ᾞ (Ὠ d.symm i))
    have ᾙ (i) : f (ᾖ i) = (W.E.὆ e' i).1 := by
      rw [ź E W.E e e' W.labels W.Ἡ]
      exact ὥ W.labels (by simpa [Ê.὆] using ᾝ (Ὠ e.symm i))
    let ᾑ := λ i => (W.D.὆ d' i).2
    let ᾒ := λ i => (W.E.὆ e' i).2
    have U : (∑ i, (ᾑ i : ὖ (ᾋ n))) + ∑ i, (ᾒ i : ὖ (ᾋ n)) =
        ((W.D.Ὁ ++ W.E.Ὁ : ὘ _) : ὖ _) := by
      rw [W.D.Ἱ d',W.E.Ἱ e']; rfl
    have ᾎ : Disjoint J.val ((∑ i, (ᾑ i : ὖ (ᾋ n))) + ∑ i, (ᾒ i : ὖ (ᾋ n))) := by
      rw [U]
      apply Multiset.disjoint_left.mpr
      intro z ᾘ mem
      rcases List.mem_append.mp (show z ∈ W.D.Ὁ ++ W.E.Ὁ from mem) with h|h
      · exact (W.D.Ὃ z h).2 ᾘ
      · exact (W.E.Ὃ z h).2 ᾘ
    have Q := (Í _).mp W.full
    obtain ⟨C,full,ᾓ⟩ := ζ ᾗ ᾖ f G Z ᾑ ᾒ
      (W.D.Ἵ d' G W.Ἢ) (W.E.Ἵ e' Z W.Ἣ)
      J.val J.nodup (by simpa only [ᾚ] using W.D.Ἴ d' ὼ)
      (by simpa only [ᾙ] using W.E.Ἴ e' ύ)
      (U ▸ Ť W.D W.E) ᾎ W.Ἤ (by
        simp only [ᾚ,ᾙ,ᾑ,ᾒ,←W.D.Ἰ d',←W.E.Ἰ e']
        simp only [Â,cons_bind] at Q ⊢; convert Q using 1; abel)
      T degree ᾐ Y S
    have a : A.length = (s+1)+G.card := by simpa [G,d] using D.ὐ
    have b : B.length = (s+1)+Z.card := by
      have count := ὥ Multiset.card W.Ἣ
      have sum := W.E.ὐ
      have bl := W.ἦ
      rw [W.E.Ἳ e'] at count
      simp only [card_map] at count
      omega
    refine ⟨C,(Í _).mpr full,?_⟩
    rw [a,b,←W.ἧ]; exact ᾓ
lemma h2_of_join_only (c : ∀ n, Odd n → 15 ≤ n → ∀ r a b, 3 ≤ a → 3+a ≤ b →
    b < n → 3+a+b ≤ n+1 → Ô n (3 ::ₘ a ::ₘ b ::ₘ r) →
    Ô n ((3+a) ::ₘ b ::ₘ r)) : ì :=
  Ŀ (λ n g k => ⟨Υ, c n g k⟩)
    ĺ į
end A

open SimpleGraph Multiset AlspachConjecture in
open scoped Classical in
theorem OMA_ALSPACH_ODD.sol :
(∀ (n : ℕ), Odd n → 15 ≤ n → ∀ (r : Multiset ℕ) (a b : ℕ),
    3 ≤ a → 3 + a ≤ b → b < n → 3 + a + b ≤ n + 1 →
    (∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = 3 ::ₘ a ::ₘ b ::ₘ r) →
    ∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = (3 + a) ::ₘ b ::ₘ r) →
  ∀ (n : ℕ), Odd n → 15 ≤ n →
    (∀ a : Multiset ℕ, (∀ x ∈ a, 3 ≤ x ∧ x ≤ n) → a.sum = n.choose 2 →
      ((a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1 ∧
       (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
       (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
       (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
       (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
       (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)) →
      ∃ C : Multiset (Cycle (completeGraph (Fin n))),
        IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = a) →
    ∀ m : Multiset ℕ, (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → m.sum = n.choose 2 →
      ∃ C : Multiset (Cycle (completeGraph (Fin n))),
        IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m :=
  A.h2_of_join_only

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H2_R1.H2 :=
  OMA_ALSPACH_ODD.sol
