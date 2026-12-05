import FormalConjectures.ErdosProblems.«593»

/-! Erdos 593: obligatory implies two-colorable, via a shift hypergraph on increasing tuples with uncountable chromatic number. -/

open Cardinal

def S {B : Type} [LinearOrder B] (n : ℕ) (u v : List B) : Prop :=
  ∃ x l y, l.length = n ∧ (x :: (l ++ [y])).Pairwise (· < ·) ∧ u = x :: l ∧ v = l ++ [y]

lemma E (n : ℕ) (C : Type) : ∃ (B : Type) (_ : LinearOrder B),
    ∀ c : List B → C, ∃ u v, S n u v ∧ c u = c v := by
  induction n generalizing C with
  | zero =>
    let B := (Order.succ (#C)).ord.ToType
    refine ⟨B, inferInstance, fun c => ?_⟩
    have hn : ¬ Function.Injective (fun x : B => c [x]) := fun hi => by
      have h := mk_le_of_injective hi
      change #(Order.succ (#C)).ord.ToType ≤ #C at h; simp at h
    rw [Function.Injective] at hn; push Not at hn
    obtain ⟨x, y, he, hne⟩ := hn
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨[x], [y], ⟨x, [], y, rfl, by simpa, rfl, rfl⟩, he⟩
    · exact ⟨[y], [x], ⟨y, [], x, rfl, by simpa, rfl, rfl⟩, he.symm⟩
  | succ n ih =>
    obtain ⟨B, i, hB⟩ := ih (Set C)
    refine ⟨B, i, fun c => ?_⟩
    obtain ⟨_, _, ⟨x, l, y, hl, p, rfl, rfl⟩, he⟩ :=
      hB fun u => {a | ∃ z, (∀ b ∈ u, b < z) ∧ c (u ++ [z]) = a}
    have hy : ∀ b ∈ x :: l, b < y := fun b hb =>
      (List.pairwise_append.mp (show ((x :: l) ++ [y]).Pairwise (· < ·) from p)).2.2 b hb y (by simp)
    obtain ⟨z, hz, hez⟩ := he.le ⟨y, hy, rfl⟩
    refine ⟨_, _, ⟨x, l ++ [y], z, by simp [hl], ?_, rfl, rfl⟩, hez.symm⟩
    exact List.pairwise_append.mpr ⟨p, by simp, fun u hu v hv => by
      rw [List.mem_singleton] at hv; subst hv
      rcases List.mem_cons.mp hu with rfl | h
      · exact (hy u (by simp)).trans (hz y (by simp))
      · exact hz _ h⟩

lemma L {B : Type} [LinearOrder B] {n u v} (h : @S B _ n u v) (d : B) :
    u.headD d < v.headD d := by
  obtain ⟨x, l, y, _, hp, rfl, rfl⟩ := h
  cases l <;> simpa using (List.pairwise_cons.mp hp).1 _ (by simp)

def H (B : Type) [LinearOrder B] (n : ℕ) : UniformHypergraph (List B) 3 where
  vertexSet := Set.univ
  edgeSet := {e | ∃ a b c, S n a b ∧ S n b c ∧ e = {a, b, c}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _
  vertexSet_eq_univ := rfl
  uniform := by
    rintro _ ⟨a, b, c, ⟨d, hd⟩, hbc, rfl⟩
    have h₁ := L ⟨d, hd⟩ d; have h₂ := L hbc d
    norm_num [Set.encard_insert_of_notMem, show a ≠ b by grind, show a ≠ c by grind, show b ≠ c by grind]

theorem OMA.solution : type_of% @Erdos593.erdos_593.variants.obligatory_implies_two_colorable := by
  classical
  intro W _ F ho
  obtain ⟨B, i, hm⟩ := E (Fintype.card W + 1) (ℕ × Bool)
  have hχ : ℵ₀ < (H B (Fintype.card W + 1)).chromaticCardinal := by
    by_contra! hle
    obtain ⟨C, hC, f, hf⟩ := csInf_mem (s := {κ : Cardinal.{0} | ∃ C : Type, #C = κ ∧ ∃ f : List B → C, (H B (Fintype.card W + 1)).IsProperColoring f})
      ⟨_, List B, rfl, id, (H B _).isProperColoring_of_injective (by decide) Function.injective_id⟩
    have : Countable C := mk_le_aleph0_iff.mp (hC.trans_le hle)
    obtain ⟨j, hj⟩ := Countable.exists_injective_nat C
    obtain ⟨v, w, hvw, he⟩ := hm fun v => (j (f v), decide (∃ u, S (Fintype.card W + 1) u v ∧ f u = f v))
    have hfw : f v = f w := hj (congrArg Prod.fst he)
    obtain ⟨u, huv, hfu⟩ : ∃ u, S (Fintype.card W + 1) u v ∧ f u = f v := by
      simpa [show ∃ u, S (Fintype.card W + 1) u w ∧ f u = f w from ⟨v, hvw, hfw⟩] using congrArg Prod.snd he
    obtain ⟨a, ha, b, hb, hab⟩ := hf _ ⟨u, v, w, huv, hvw, rfl⟩
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all
  obtain ⟨f, _, hf⟩ := ho _ (H B _) hχ
  let T := Finset.univ.image fun w : W => (f w).head?
  let m (b : B) := decide (some b ∉ T)
  refine ⟨fun a => ⟨(f a).findIdx m % 2, Nat.mod_lt _ (by decide)⟩, fun e he => ?_⟩
  obtain ⟨a, b, _, hab, _, heq⟩ := hf (show f '' e ∈ (F.toHypergraph.image f).edgeSet from ⟨e, he, rfl⟩)
  obtain ⟨x, hx, hfx⟩ : a ∈ f '' e := heq.symm ▸ Set.mem_insert _ _
  obtain ⟨y, hy, hfy⟩ : b ∈ f '' e := heq.symm ▸ (by simp)
  refine ⟨x, hx, y, hy, fun hc => ?_⟩
  rcases (hfx ▸ hfy ▸ hab : S (Fintype.card W + 1) (f x) (f y)) with ⟨q, l, r, hl, hp, hxa, hyb⟩
  obtain ⟨z, hz, hz'⟩ : ∃ z ∈ l, some z ∉ T := by
    by_contra! h
    have hcard := Finset.card_le_card_of_injOn (s := l.toFinset) (t := T) some
      (fun z hz => h z (by simpa using hz)) (fun _ _ _ _ eq => Option.some.inj eq)
    rw [List.toFinset_card_of_nodup (((List.pairwise_append.mp (List.pairwise_cons.mp hp).2).1).imp ne_of_lt), hl] at hcard
    have hle : T.card ≤ Fintype.card W := Finset.card_image_le.trans_eq Finset.card_univ
    omega
  have hidx : l.findIdx m < l.length := List.findIdx_lt_length_of_exists ⟨z, hz, by simp [m, hz']⟩
  have hq : m q = false := by simp [m, T]; exact ⟨x, by simp [hxa]⟩
  have eq : (f x).findIdx m % 2 = (f y).findIdx m % 2 := congrArg Fin.val hc
  rw [hxa, hyb, List.findIdx_cons, List.findIdx_append] at eq
  simp only [hq, Bool.cond_false, hidx, if_true] at eq; omega
