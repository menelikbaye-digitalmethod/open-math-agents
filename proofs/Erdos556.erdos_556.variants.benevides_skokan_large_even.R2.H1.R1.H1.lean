import OMAReductions.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R1
import Mathlib
/-! . -/

open SimpleGraph Finset
open scoped Fin.NatCast

namespace Z
abbrev đ := Finset
abbrev Ē := SimpleGraph
abbrev ē := Fintype
abbrev Ĕ := Fin
abbrev ĕ {α} [PartialOrder α] [OrderBot α] (a b : α) := Disjoint a b
abbrev Ė := cycleGraph
abbrev ė {α β} (f : α → β) := Function.Injective f
abbrev Ę {α β} (f : α → β) := Set.range f
abbrev ę := Equiv.Perm
abbrev Ě (n : ℕ) := Fin.last n
abbrev ķ {α β : Sort*} (f : α → β) {a b : α} (h : a = b) := congrArg f h
abbrev ĸ {n} {i j : Ĕ n} (h : i.1 = j.1) := Fin.ext h
abbrev Ĺ {a b : Prop} (h : a) : a ∨ b := Or.inl h
abbrev ĺ {a b : Prop} (h : b) : a ∨ b := Or.inr h
abbrev Ļ := finRotate
abbrev ļ (n : ℕ) : (0 : ℝ) ≤ n := Nat.cast_nonneg n
abbrev Ľ := @Fin.Embedding.snoc_castSucc
abbrev ľ := @Fin.Embedding.snoc_last
abbrev Ŀ := @Nat.mod_eq_of_lt
abbrev ŀ := @Fin.val_castSucc
abbrev Ł := @Fin.val_succ
abbrev ł := @Fin.val_last
abbrev Ń := @Fin.val_zero
abbrev ń := @Fin.sum_univ_four
abbrev Ņ := @dif_pos
abbrev ņ := @dif_neg
abbrev Ň := @sum_add_distrib
abbrev ň := @card_map
abbrev Ŋ := @union_comm
abbrev ŋ := @card_univ
abbrev Ō := @and_comm
abbrev ō := @smul_eq_mul
abbrev Ŏ := @sum_const
abbrev ŏ := @true_and
abbrev Ő := @mem_filter
abbrev ő := @mem_singleton
section
variable {α : Type*} {s t : đ α}
abbrev ě {p : α → Prop} [DecidablePred p] {a} (h : a ∈ s.filter p) := mem_filter.mp h
abbrev Ĝ {p : α → Prop} [DecidablePred p] {a} (h : a ∈ s ∧ p a) := mem_filter.mpr h
abbrev ĝ (h : ĕ s t) := Finset.disjoint_left.mp h
abbrev Ğ (h : ∀ a, a ∈ s → a ∉ t) := Finset.disjoint_left.mpr (λ a ↦ h a)
abbrev ğ (h : 0 < #s) := Finset.card_pos.mp h
abbrev Ġ (h : s ⊆ t) := card_le_card h
abbrev ġ [ē α] (x : α) := mem_univ x
abbrev Ģ (h : 1 < #s) (a : α) := exists_mem_ne h a
abbrev ģ (p : α → Prop) [DecidablePred p] (s : đ α) := card_filter_add_card_filter_not (s := s) p
variable [DecidableEq α]
abbrev Ĥ {a} (h : a ∈ s \ t) := mem_sdiff.mp h
abbrev ĥ {a} (h : a ∈ s ∧ a ∉ t) := mem_sdiff.mpr h
abbrev Ħ {a} (h : a ∈ s ∪ t) := mem_union.mp h
abbrev ħ {a b} (h : a ≠ b ∧ a ∈ s) := mem_erase.mpr h
abbrev Ĩ {a b} (h : a ∈ insert b s) := mem_insert.mp h
abbrev ĩ {u : đ α} (h : ĕ s u ∧ ĕ t u) := disjoint_union_left.mpr h
abbrev Ī {u : đ α} (h : ĕ s t ∧ ĕ s u) := disjoint_union_right.mpr h
abbrev ī (h : s ∩ t = ∅) := disjoint_iff_inter_eq_empty.mpr h
abbrev Ĭ {β : Type*} {u : đ β} {f : β → đ α} {b} (h : ∃ a ∈ u, b ∈ f a) := mem_biUnion.mpr h
abbrev ĭ {a} (t : đ α) (h : a ∈ s) := mem_union_left t h
abbrev Į {a} (s : đ α) (h : a ∈ t) := mem_union_right s h
abbrev į (s t : đ α) := card_union_le s t
abbrev İ (s t : đ α) := card_union_add_card_inter s t
abbrev Ĳ (h : #s < #t) := exists_mem_notMem_of_card_lt_card h
abbrev ĳ := @sdiff_subset α _ s t
abbrev Ĵ (a : α) (s : đ α) := erase_subset a s
abbrev ĵ {a} (h : a ∈ s) := card_erase_add_one h
abbrev Ķ (h : s ⊆ t) := card_sdiff_add_card_eq_card h
end


def À (a b : Ĕ 4) : Ĕ 3 :=
  if a.1 / 2 = b.1 / 2 then 0 else if a.1 % 2 = b.1 % 2 then 1 else 2

def Á (c : Ĕ 3) (a : Ĕ 4) : Ĕ 4 :=
  ![![1,0,3,2], ![2,3,0,1], ![3,2,1,0]] c a

lemma Â : ∀ a b : Ĕ 4, À a b = À b a := by decide
lemma Ã : ∀ c a, Á c a ≠ a := by decide
lemma Ä : ∀ c a, À a (Á c a) = c := by decide
lemma Å : ∀ {a b : Ĕ 4} {c : Ĕ 3}, a ≠ b → c ≠ À a b →
    a ≠ Á c b ∧ Á c a ≠ b ∧ Á c a ≠ Á c b := by decide

abbrev Æ := {p : Ĕ 4 × Ĕ 4 × Ĕ 3 // p.1 < p.2.1 ∧ p.2.2 ≠ À p.1 p.2.1}


abbrev Ç := Ĕ 4 → Ĕ 4 → Ĕ 3 → Prop
variable {V : Type*}
abbrev È (V : Type*) := Ĕ 3 → Ē V
abbrev É (V : Type*) := Ĕ 4 → đ V
abbrev Ê (G : Ē V) := DecidableRel G.Adj
abbrev Ë (c : È V) := ∀ i, DecidableRel (c i).Adj
abbrev Ì (G : Ē V) {n : ℕ} (p : Ĕ (n + 1) ↪ V) := ∀ i : Ĕ n, G.Adj (p i.castSucc) (p i.succ)
abbrev Í {k : ℕ} (W : Ĕ k → đ V) := ∀ i j, i ≠ j → ĕ (W i) (W j)
abbrev Î (c : È V) := ∀ x y : V, x ≠ y → ∃ k, (c k).Adj x y
abbrev Ï (c : È V) := ∀ (i j : Ĕ 3) (x y : V), (c i).Adj x y → (c j).Adj x y → i = j
abbrev Ð (c : È V) (W : É V) := ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j, (c (À i j)).Adj x y

lemma Ñ (G : Ē V) {r : ℕ} (L : Ĕ r → ℕ)
    (v : (i : Ĕ r) → Ĕ (L i + 1) → V) (m : 3 ≤ ∑ i, (L i + 1))
    (t : ė λ a : (i : Ĕ r) × Ĕ (L i + 1) ↦ v a.1 a.2)
    (o : ∀ i (j : Ĕ (L i)), G.Adj (v i j.castSucc) (v i j.succ))
    (q : ∀ i, G.Adj (v i (Ě (L i))) (v (Ļ r i) 0)) :
    Ė (∑ i, (L i + 1)) ⊑ G := by
  classical
  cases r with
  | zero => simp at m
  | succ r =>
    let N := ∑ i : Ĕ (r + 1), (L i + 1)
    let e : ((i : Ĕ (r + 1)) × Ĕ (L i + 1)) ≃ Ĕ N := finSigmaFinEquiv
    let f a := v (e.symm a).1 (e.symm a).2
    have l i j : (e ⟨i, j⟩).1 = (∑ k : Ĕ i.1, (L (Fin.castLE i.2.le k) + 1)) + j.1 :=
      finSigmaFinEquiv_apply (n := λ i ↦ L i + 1) ⟨i, j⟩
    have u i j : f (e ⟨i, j⟩) = v i j :=
      ķ (λ a : (i : Ĕ (r + 1)) × Ĕ (L i + 1) ↦ v a.1 a.2) (e.symm_apply_apply ⟨i, j⟩)
    have g a : (Ļ N a).1 = (a.1 + 1) % N := by
      rw [finRotate_apply]; simp [Fin.val_add, Ŀ (by omega : 1 < N)]
    have p (a : Ĕ N) : G.Adj (f a) (f (Ļ N a)) := by
      obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective a
      refine Fin.lastCases ?_ (λ k ↦ ?_) j
      · have E : Ļ N (e ⟨i, Ě (L i)⟩) = e ⟨Ļ (r + 1) i, 0⟩ := by
          refine Fin.lastCases ?_ (λ j ↦ ?_) i
          · apply ĸ; rw [g, l, finRotate_last, l]
            simp only [ł, Ń, add_zero]
            have I : N = (∑ k : Ĕ r, (L k.castSucc + 1)) + (L (Ě r) + 1) := Fin.sum_univ_castSucc _
            change ((∑ k : Ĕ r, (L k.castSucc + 1)) + L (Ě r) + 1) % N = 0
            rw [show (∑ k : Ĕ r, (L k.castSucc + 1)) + L (Ě r) + 1 = N by omega, Nat.mod_self]
          · have s : Ļ (r + 1) j.castSucc = j.succ := finRotate_of_lt j.2
            apply ĸ; rw [g, l, s, l]
            simp only [ł, Ń, add_zero]
            have x : (∑ k : Ĕ j.succ.1, (L (Fin.castLE j.succ.2.le k) + 1)) =
                (∑ k : Ĕ j.castSucc.1, (L (Fin.castLE j.castSucc.2.le k) + 1)) + (L j.castSucc + 1) := by
              change (∑ k : Ĕ (j.1 + 1), _) = _; rw [Fin.sum_univ_castSucc]; rfl
            have d := (e ⟨j.succ, 0⟩).2; rw [l] at d; simp only [Ń, add_zero, x] at d
            rw [x, Ŀ (by omega)]; omega
        rw [E, u, u]; exact q i
      · have z : Ļ N (e ⟨i, k.castSucc⟩) = e ⟨i, k.succ⟩ := by
          apply ĸ; rw [g, l, l]; have d := (e ⟨i, k.succ⟩).2; rw [l] at d
          simp only [ŀ, Ł] at d ⊢; rw [Ŀ (by omega)]; omega
        rw [z, u, u]; exact o i k
    have b (a c : Ĕ N) (w : (c - a).1 = 1) : G.Adj (f a) (f c) := by
      have H := a.2; have F := c.2; rw [Fin.val_sub] at w
      suffices c = Ļ N a by rw [this]; exact p a
      apply ĸ; rw [g]
      by_cases y : a.1 ≤ c.1
      · rw [show N - a.1 + c.1 = N + (c.1 - a.1) by omega, Nat.add_mod_left, Ŀ (by omega)] at w
        rw [Ŀ (by omega)]; omega
      · rw [Ŀ (by omega)] at w
        rw [show a.1 + 1 = N by omega, Nat.mod_self]; omega
    exact ⟨⟨⟨f, λ h ↦ (cycleGraph_adj'.mp h).elim (λ h ↦ (b _ _ h).symm) (b _ _)⟩, t.comp e.symm.injective⟩⟩

lemma Ò (G : Ē V) {k l : ℕ}
    (p : Ĕ (k + 1) ↪ V) (q : Ĕ (l + 1) ↪ V) (d : 3 ≤ k + l + 2)
    (c : ∀ i j, p i ≠ q j) (m : Ì G p)
    (g : Ì G q)
    (f : G.Adj (p (Ě k)) (q 0)) (e : G.Adj (q (Ě l)) (p 0)) :
    Ė (k + l + 2) ⊑ G := by
  let L : Ĕ 2 → ℕ := ![k, l]
  let v : (i : Ĕ 2) → Ĕ (L i + 1) → V := Fin.cases (p ·) (Fin.cases (q ·) λ j ↦ j.elim0)
  have n : ∑ i : Ĕ 2, (L i + 1) = k + l + 2 := by simp [L, Fin.sum_univ_two]; omega
  rw [← n]
  exact Ñ G L v (by omega)
    (by rintro ⟨i, a⟩ ⟨j, b⟩ h; fin_cases i <;> fin_cases j
        · exact ķ (Sigma.mk 0) (p.injective h)
        · exact (c a b h).elim
        · exact (c b a h.symm).elim
        · exact ķ (Sigma.mk 1) (q.injective h))
    (λ i ↦ by fin_cases i; exact m; exact g)
    (λ i ↦ by fin_cases i; exact f; exact e)

lemma Ó (G : Ē V) {k l : ℕ}
    (p : Ĕ (k + 1) ↪ V) (q : Ĕ (l + 1) ↪ V) (u v : V)
    (c : ∀ i j, p i ≠ q j) (m : u ∉ Ę p) (e : v ∉ Ę p)
    (g : u ∉ Ę q) (d : v ∉ Ę q) (f : u ≠ v)
    (x : Ì G p)
    (t : Ì G q)
    (o : G.Adj u (p 0)) (s : G.Adj (p (Ě k)) v)
    (n : G.Adj v (q 0)) (r : G.Adj (q (Ě l)) u) :
    Ė (k + l + 4) ⊑ G := by
  let L : Ĕ 4 → ℕ := ![k, 0, l, 0]
  let w : (i : Ĕ 4) → Ĕ (L i + 1) → V :=
    Fin.cases (p ·) (Fin.cases (λ _ ↦ v) (Fin.cases (q ·) (Fin.cases (λ _ ↦ u) λ j ↦ j.elim0)))
  have y : ∑ i : Ĕ 4, (L i + 1) = k + l + 4 := by simp [L, ń]; omega
  rw [← y]
  exact Ñ G L w (by omega)
    (by rintro ⟨i, a⟩ ⟨j, b⟩ h; fin_cases i <;> fin_cases j <;> first
        | exact ķ (Sigma.mk _) (p.injective h) | exact ķ (Sigma.mk _) (q.injective h)
        | exact ķ (Sigma.mk _) (ĸ (by have := a.2; have := b.2; dsimp [L] at *; omega))
        | exact (e ⟨_, h⟩).elim | exact (e ⟨_, h.symm⟩).elim | exact (m ⟨_, h⟩).elim | exact (m ⟨_, h.symm⟩).elim
        | exact (d ⟨_, h⟩).elim | exact (d ⟨_, h.symm⟩).elim | exact (g ⟨_, h⟩).elim | exact (g ⟨_, h.symm⟩).elim
        | exact (c _ _ h).elim | exact (c _ _ h.symm).elim | exact (f h).elim | exact (f h.symm).elim)
    (λ i ↦ by fin_cases i; exact x; exact λ j ↦ j.elim0; exact t; exact λ j ↦ j.elim0)
    (λ i ↦ by fin_cases i; exact s; exact n; exact r; exact o)

lemma Ô (G : Ē V) [Ê G]
    (X Y : đ V) (a : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) :
    ∀ x ∈ X, #(Y.filter λ y ↦ ¬ G.Adj x y) ≤ 0 := λ x c ↦ by
  rw [filter_eq_empty_iff.mpr λ y b d ↦ d (a x c y b)]; simp

def Õ (G : Ē V) [Ê G]
    (A B C D : đ V) (v : V) : Prop :=
  (4 ≤ #(A.filter (G.Adj v)) ∧ 4 ≤ #(C.filter (G.Adj v))) ∨
  (4 ≤ #(B.filter (G.Adj v)) ∧ 4 ≤ #(D.filter (G.Adj v)))

instance (G : Ē V) [Ê G]
    (A B C D : đ V) (v : V) : Decidable (Õ G A B C D v) := by unfold Õ; infer_instance

def Ö (k : Ĕ 3 × Ĕ 2) : Ĕ 4 → Ĕ 4 :=
  ![![![0,1,2,3], ![0,1,3,2]], ![![0,2,1,3], ![0,2,3,1]], ![![0,3,1,2], ![0,3,2,1]]] k.1 k.2

lemma Ø (k : Ĕ 3 × Ĕ 2) : ė (Ö k) := by
  rcases k with ⟨c, t⟩; fin_cases c <;> fin_cases t <;> decide

lemma Ù (k : Ĕ 3 × Ĕ 2) :
    À (Ö k 0) (Ö k 1) = k.1 ∧ À (Ö k 2) (Ö k 3) = k.1 := by
  rcases k with ⟨c, t⟩; fin_cases c <;> fin_cases t <;> decide

def Ú (c : È V) [Ë c]
    (W : É V) (k : Ĕ 3 × Ĕ 2) (v : V) : Prop :=
  Õ (c k.1) (W (Ö k 0)) (W (Ö k 1)) (W (Ö k 2)) (W (Ö k 3)) v

instance (c : È V) [Ë c]
    (W : É V) (k : Ĕ 3 × Ĕ 2) (v : V) : Decidable (Ú c W k v) := by
  unfold Ú; infer_instance

lemma Û (G : Ē V) {b : ℕ} (L R : Ĕ b → ℕ)
    (x : (i : Ĕ b) → Ĕ (L i + 1) → V) (y : (i : Ĕ b) → Ĕ (R i + 1) → V)
    (n : 3 ≤ (∑ i, (L i + 1)) + ∑ i, (R i + 1))
    (p : ė λ a : (i : Ĕ b) × Ĕ (L i + 1) ↦ x a.1 a.2)
    (o : ė λ a : (i : Ĕ b) × Ĕ (R i + 1) ↦ y a.1 a.2)
    (d : ∀ i j a c, x i a ≠ y j c)
    (m : ∀ i (j : Ĕ (L i)), G.Adj (x i j.castSucc) (x i j.succ))
    (k : ∀ i (j : Ĕ (R i)), G.Adj (y i j.castSucc) (y i j.succ))
    (l : ∀ i, G.Adj (x i (Ě (L i))) (y i 0))
    (g : ∀ i, G.Adj (y i (Ě (R i))) (x (Ļ b i) 0)) :
    Ė ((∑ i, (L i + 1)) + ∑ i, (R i + 1)) ⊑ G := by
  classical
  let K i := L i + R i + 1
  let v (i : Ĕ b) (j : Ĕ (K i + 1)) : V :=
    if h : j.1 < L i + 1 then x i ⟨j.1, h⟩ else y i ⟨j.1 - (L i + 1), by have := j.2; dsimp [K] at *; omega⟩
  have f : ∑ i, (K i + 1) = (∑ i, (L i + 1)) + ∑ i, (R i + 1) := by
    rw [← Ň]; exact sum_congr rfl λ i _ ↦ by dsimp [K]; omega
  rw [← f]
  refine Ñ G K v (by omega) ?_ ?_ ?_
  · rintro ⟨i, a⟩ ⟨j, c⟩ hac; change v i a = v j c at hac; dsimp only [v] at hac
    split at hac <;> split at hac
    · have e := @p ⟨i, _⟩ ⟨j, _⟩ hac
      cases ķ Sigma.fst e; exact ķ _ (ĸ (ķ (λ z : (i : Ĕ b) × Ĕ (L i + 1) ↦ z.2.1) e))
    · exact (d _ _ _ _ hac).elim
    · exact (d _ _ _ _ hac.symm).elim
    · have e := @o ⟨i, _⟩ ⟨j, _⟩ hac
      cases ķ Sigma.fst e; exact ķ _ (ĸ (by have := ķ (λ z : (i : Ĕ b) × Ĕ (R i + 1) ↦ z.2.1) e; dsimp at this; omega))
  · intro i j; have q := j.2; dsimp only [v]
    by_cases h : j.1 < L i
    · rw [Ņ (by simp; omega), Ņ (by simp; omega)]; exact m i ⟨j.1, h⟩
    · by_cases e : j.1 = L i
      · rw [Ņ (by simp; omega), ņ (by simp; omega)]
        convert l i using 1 <;> congr 1 <;> exact ĸ (by simp; omega)
      · rw [ņ (by simp; omega), ņ (by simp; omega)]
        convert k i ⟨j.1 - (L i + 1), by dsimp [K] at q; omega⟩ using 1
        congr 1; congr 1; exact ĸ (by simp; omega)
  · intro i; dsimp only [v]; rw [ņ (by simp only [ł]; dsimp [K]; omega), Ņ (by simp)]
    convert g i using 1 <;> congr 1; apply ĸ
    · simp only [ł]; dsimp [K]; omega

lemma Ü (G : Ē V)
    {b t k l : ℕ} (υ : 2 ≤ b) (Z : k ≤ b) (φ : l + 1 ≤ b)
    (p : Ĕ (b + l + 2 * t) ↪ V) (q : Ĕ (b + k) ↪ V) (x : Ĕ k ↪ V) (y : Ĕ l ↪ V)
    (J : ∀ i j, p i ≠ q j) (I : ∀ i j, p i ≠ x j) (H : ∀ i j, p i ≠ y j)
    (F : ∀ i j, q i ≠ x j) (E : ∀ i j, q i ≠ y j) (z : ∀ i j, x i ≠ y j)
    (g : ∀ i j, G.Adj (p i) (q j))
    (r : ∀ i j, j.1 = i.1 + 1 → j.1 ≤ 2 * t → G.Adj (p i) (p j))
    (f : ∀ (j : Ĕ k) (i : Ĕ (b + k)), (i.1 = 2 * j.1 ∨ i.1 = 2 * j.1 + 1) → G.Adj (x j) (q i))
    (e : ∀ (j : Ĕ l) (i : Ĕ (b + l + 2 * t)), (i.1 = 2 * t + 2 * j.1 + 1 ∨ i.1 = 2 * t + 2 * j.1 + 2) → G.Adj (y j) (p i)) :
    Ė (2 * (b + k + l + t)) ⊑ G := by
  classical
  let m (i : Ĕ b) := if i.1 = 0 then 2 * t else if i.1 ≤ l then 2 else 0
  let o (i : Ĕ b) := if i.1 < k then 2 else 0
  let M (a : (i : Ĕ b) × Ĕ (m i + 1)) : Ĕ (b + l + 2 * t) ⊕ Ĕ l :=
    if h : a.1.1 = 0 then .inl ⟨a.2.1, by have := a.2.2; dsimp [m] at *; simp [h] at this; omega⟩
    else if n : a.1.1 ≤ l then
      if a.2.1 = 1 then .inr ⟨a.1.1 - 1, by omega⟩
      else .inl ⟨2 * t + 2 * a.1.1 - 1 + a.2.1 / 2, by have := a.1.2; have := a.2.2; dsimp [m] at *; simp [h, n] at this; omega⟩
    else .inl ⟨2 * t + l + a.1.1, by have := a.1.2; omega⟩
  let L (a : (i : Ĕ b) × Ĕ (o i + 1)) : Ĕ (b + k) ⊕ Ĕ k :=
    if h : a.1.1 < k then
      if a.2.1 = 1 then .inr ⟨a.1.1, h⟩
      else .inl ⟨2 * a.1.1 + a.2.1 / 2, by have := a.2.2; dsimp [o] at *; simp [h] at this; omega⟩
    else .inl ⟨a.1.1 + k, by have := a.1.2; omega⟩
  have P : ė M := by
    rintro ⟨i, a⟩ ⟨j, c⟩ he
    have K : a.1 ≤ m i := Nat.le_of_lt_succ a.2; have u : c.1 ≤ m j := Nat.le_of_lt_succ c.2
    have N : i.1 = j.1 ∧ a.1 = c.1 := by
      clear G p q x y J I H F E z g r f e L o
      dsimp only [M, m] at he K u
      split at he <;> split at he <;> (try split at he) <;> (try split at he) <;> (try split at he) <;> (try split at he) <;> (try simp_all) <;> omega
    cases ĸ N.1; exact ķ _ (ĸ N.2)
  have T : ė L := by
    rintro ⟨i, a⟩ ⟨j, c⟩ he
    have K : a.1 ≤ o i := Nat.le_of_lt_succ a.2; have u : c.1 ≤ o j := Nat.le_of_lt_succ c.2
    have N : i.1 = j.1 ∧ a.1 = c.1 := by
      clear G p q x y J I H F E z g r f e M m P
      dsimp only [L, o] at he K u
      split at he <;> split at he <;> (try split at he) <;> (try split at he) <;> (try simp_all) <;> omega
    cases ĸ N.1; exact ķ _ (ĸ N.2)
  let X i j := Sum.elim p y (M ⟨i, j⟩)
  let Y i j := Sum.elim q x (L ⟨i, j⟩)
  have S i j a c : X i a ≠ Y j c := by
    dsimp only [X, Y]; cases M ⟨i, a⟩ <;> cases L ⟨j, c⟩
    · exact J _ _
    · exact I _ _
    · exact (E _ _).symm
    · exact (z _ _).symm
  have R i (j : Ĕ (m i)) : G.Adj (X i j.castSucc) (X i j.succ) := by
    have s := j.2; dsimp only [X, M]
    by_cases h : i.1 = 0
    · simp only [h, Ņ, Sum.elim_inl]
      exact r _ _ (by simp) (by dsimp [m] at s; simp [h] at s; change j.1 + 1 ≤ 2 * t; omega)
    · by_cases n : i.1 ≤ l
      · have d : j.1 = 0 ∨ j.1 = 1 := by dsimp [m] at s; simp [h, n] at s; omega
        rcases d with d | d
        · simp only [h, n, Ņ, ŀ, Ł, d, show (0 : ℕ) ≠ 1 by omega, ↓reduceIte]
          exact (e _ _ (Ĺ (by dsimp; omega))).symm
        · simp only [h, n, Ņ, ŀ, Ł, d, show (1 : ℕ) + 1 ≠ 1 by omega, ↓reduceIte]
          exact e _ _ (ĺ (by dsimp; omega))
      · dsimp [m] at s; simp [h, n] at s
  have Q i (j : Ĕ (o i)) : G.Adj (Y i j.castSucc) (Y i j.succ) := by
    have s := j.2; dsimp only [Y, L]
    by_cases h : i.1 < k
    · have d : j.1 = 0 ∨ j.1 = 1 := by dsimp [o] at s; simp [h] at s; omega
      rcases d with d | d
      · simp only [h, Ņ, ŀ, Ł, d, show (0 : ℕ) ≠ 1 by omega, ↓reduceIte, Sum.elim_inl, Sum.elim_inr]
        exact (f _ _ (Ĺ rfl)).symm
      · simp only [h, Ņ, ŀ, Ł, d, show (1 : ℕ) + 1 ≠ 1 by omega, ↓reduceIte, Sum.elim_inl, Sum.elim_inr]
        exact f _ _ (ĺ rfl)
    · dsimp [o] at s; simp [h] at s
  have w i (j : Ĕ (m i + 1)) (s : j.1 = 0 ∨ j.1 = m i) : ∃ a, X i j = p a := by
    dsimp only [X, M]; split; · exact ⟨_, rfl⟩
    · rename_i h; split
      · rename_i n; split
        · rename_i d; have O : m i = 2 := by simp [m, h, n]
          omega
        · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  have v i (j : Ĕ (o i + 1)) (s : j.1 = 0 ∨ j.1 = o i) : ∃ a, Y i j = q a := by
    dsimp only [Y, L]; split
    · rename_i h; split
      · rename_i d; have O : o i = 2 := by simp [o, h]
        omega
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have χ : ∑ i : Ĕ b, (m i + 1) = b + 2 * t + 2 * l := by
    have : NeZero b := ⟨by omega⟩
    have ω (i : Ĕ b) : m i = (if i.1 = 0 then 2 * t else 0) + (if i.1 ≠ 0 ∧ i.1 ≤ l then 2 else 0) := by
      dsimp only [m]; split_ifs <;> omega
    have U : #(univ.filter λ i : Ĕ b ↦ i.1 = 0) = 1 := by
      rw [show univ.filter (λ i : Ĕ b ↦ i.1 = 0) = {0} by
        ext i; simp only [Ő, mem_univ, ŏ, ő]; simpa only [Ń] using Fin.val_eq_val i 0, card_singleton]
    have W : #(univ.filter λ i : Ĕ b ↦ i.1 ≠ 0 ∧ i.1 ≤ l) = l := by
      rw [show univ.filter (λ i : Ĕ b ↦ i.1 ≠ 0 ∧ i.1 ≤ l) = Ioc (0 : Ĕ b) ⟨l, by omega⟩ by
        ext i; simp only [Ő, mem_univ, ŏ, mem_Ioc, Fin.lt_def, Fin.le_def, Ń]; omega, Fin.card_Ioc]; simp
    simp_rw [ω, Ň, ← sum_filter]; simp only [Ŏ, U, W, ŋ, Fintype.card_fin, ō]; omega
  have ψ : ∑ i : Ĕ b, (o i + 1) = b + 2 * k := by
    have u : #(univ.filter λ i : Ĕ b ↦ i.1 < k) = k := by rw [Fin.card_filter_val_lt, Nat.min_eq_right Z]
    rw [Ň]; simp only [o, ← sum_filter, Ŏ, u, ŋ, Fintype.card_fin, ō]; omega
  rw [show 2 * (b + k + l + t) = (∑ i, (m i + 1)) + ∑ i, (o i + 1) by omega]
  exact Û G m o X Y (by omega)
    ((p.injective.sumElim y.injective H).comp P) ((q.injective.sumElim x.injective F).comp T)
    S R Q
    (λ i ↦ let ⟨a, K⟩ := w i (Ě _) (ĺ rfl); let ⟨c, u⟩ := v i 0 (Ĺ rfl); K ▸ u ▸ g a c)
    (λ i ↦ let ⟨a, K⟩ := v i (Ě _) (ĺ rfl); let ⟨c, u⟩ := w (Ļ b i) 0 (Ĺ rfl); K ▸ u ▸ (g c a).symm)

lemma Ý (G : Ē V) {k : ℕ} (p : Ĕ (k + 1) ↪ V)
    (a : Ì G p) :
    ∃ q : Ĕ (k + 1) ↪ V, q 0 = p (Ě k) ∧ q (Ě k) = p 0 ∧
      (Ì G q) ∧ (∀ i, ∃ j, q i = p j) :=
  ⟨⟨λ i ↦ p i.rev, λ _ _ h ↦ Fin.rev_injective (p.injective h)⟩,
    ķ p (Fin.rev_zero _), ķ p (Fin.rev_last _),
    λ i ↦ by change G.Adj (p i.castSucc.rev) (p i.succ.rev); simpa only [Fin.rev_castSucc, Fin.rev_succ] using (a i.rev).symm,
    λ i ↦ ⟨i.rev, rfl⟩⟩

lemma Þ (c : È V) [Ë c]
    (W : É V) (i : Ĕ 3) (v : V) :
    (∃ t : Ĕ 2, Ú c W (i, t) v) ↔
    ∃ a b : Ĕ 4, a ≠ b ∧ À a b ≠ i ∧ 4 ≤ #((W a).filter ((c i).Adj v)) ∧ 4 ≤ #((W b).filter ((c i).Adj v)) := by
  fin_cases i <;> simp [Fin.exists_fin_succ, Ú, Õ, Ö, À] <;> tauto


variable [DecidableEq V]
abbrev à (c : È V) [Ë c] (W T : É V) :=
  ∀ i, ∀ v ∈ T i \ W i, ∀ j, j ≠ i → #((W j).filter λ w ↦ ¬ (c (À i j)).Adj v w) ≤ 12

lemma á {A : Type*} [ē A] {k l : ℕ}
    (c : k ≤ l) (f : Ĕ k ↪ A) (a : l ≤ Fintype.card A) :
    ∃ g : Ĕ l ↪ A, ∀ i : Ĕ k, g (Fin.castLE c i) = f i := by
  classical
  revert a
  induction l, c using Nat.le_induction with
  | base => exact λ _ ↦ ⟨f, λ _ ↦ rfl⟩
  | succ n hkn ih =>
    intro h
    obtain ⟨g, j⟩ := ih (by omega)
    have b : ¬ Function.Surjective g := λ e ↦ by
      have := Fintype.card_le_of_surjective g e; simp at this; omega
    obtain ⟨x, d⟩ : ∃ x : A, x ∉ Ę g := by simpa [Function.Surjective] using b
    exact ⟨Fin.Embedding.snoc g d, λ i ↦ by change Fin.Embedding.snoc g d (Fin.castLE hkn i).castSucc = f i; rw [Ľ, j]⟩

lemma â (G : Ē V) [Ê G]
    (X Y : đ V) {r d : ℕ} (U : 1 ≤ r) (T : r + 1 ≤ #X) (W : r + 2 * d ≤ #Y)
    (F : ĕ X Y) (g : ∀ x ∈ X, #(Y.filter (λ y ↦ ¬ G.Adj x y)) ≤ d)
    {a b : V} (S : a ∈ X) (Q : b ∈ X) (R : a ≠ b) :
    ∃ p : Ĕ (2 * r + 1) ↪ V, p 0 = a ∧ p (Ě (2 * r)) = b ∧
      (Ì G p) ∧ (∀ i, p i ∈ X ∪ Y) := by
  classical
  obtain ⟨e, K⟩ := á (show 2 ≤ r + 1 by omega)
    ⟨λ i : Ĕ 2 ↦ if i = 0 then (⟨a, S⟩ : X) else ⟨b, Q⟩,
      λ i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩ (by simpa using T)
  let σ := Equiv.swap (1 : Ĕ (r + 1)) (Ě r)
  let x : Ĕ (r + 1) ↪ V := ⟨λ i ↦ (e (σ i)).1, Subtype.val_injective.comp (e.injective.comp σ.injective)⟩
  have E : x 0 = a := by
    have I : (0 : Ĕ (r + 1)) ≠ 1 := λ h ↦ by
      have := ķ Fin.val h; simp [Ŀ (by omega : 1 < r + 1)] at this
    have H : (0 : Ĕ (r + 1)) ≠ Ě r := λ h ↦ by have := ķ Fin.val h; simp at this; omega
    have J : (e 0).1 = a := ķ Subtype.val (K 0)
    change (e (Equiv.swap 1 (Ě r) 0)).1 = a
    rwa [Equiv.swap_apply_of_ne_of_ne I H]
  have w : x (Ě r) = b := by
    have v : (1 : Ĕ (r + 1)) = Fin.castLE (by omega) (1 : Ĕ 2) := ĸ (by simp [Ŀ (by omega : 1 < r + 1)])
    have P : (e 1).1 = b := v.symm ▸ ķ Subtype.val (K 1)
    change (e (Equiv.swap 1 (Ě r) (Ě r))).1 = b
    rwa [Equiv.swap_apply_right]
  have k i : x i ∈ X := (e (σ i)).2
  let t (i : Ĕ r) := Y.filter λ y ↦ G.Adj (x i.castSucc) y ∧ G.Adj (x i.succ) y
  have u i : r ≤ #(t i) := by
    have ω := g _ (k i.castSucc); have Z := g _ (k i.succ)
    have q : Y ⊆ t i ∪ (Y.filter (¬ G.Adj (x i.castSucc) ·) ∪ Y.filter (¬ G.Adj (x i.succ) ·)) := λ y n ↦ by
      by_cases v : G.Adj (x i.castSucc) y
      · by_cases L : G.Adj (x i.succ) y
        · exact ĭ _ (Ĝ ⟨n, v, L⟩)
        · exact Į _ (Į _ (Ĝ ⟨n, L⟩))
      · exact Į _ (ĭ _ (Ĝ ⟨n, v⟩))
    have := (Ġ q).trans (į ..)
    have := į (Y.filter (¬ G.Adj (x i.castSucc) ·)) (Y.filter (¬ G.Adj (x i.succ) ·))
    omega
  obtain ⟨y, n, l⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp λ s ↦ by
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, N⟩
    · simp
    exact (by simpa using card_le_univ s : #s ≤ r).trans ((u i).trans (Ġ λ z M ↦ Ĭ ⟨i, N, M⟩))
  have m i : y i ∈ Y := (ě (l i)).1
  have o i j : x i ≠ y j := λ h ↦ ĝ F (k i) (h ▸ m j)
  let f (i : Ĕ (2 * r + 1)) : V :=
    if h : i.1 % 2 = 0 then x ⟨i.1 / 2, by omega⟩ else y ⟨i.1 / 2, by omega⟩
  have O : ė f := λ i j c ↦ by
    dsimp only [f] at c; split at c <;> split at c
    · exact ĸ (by have := ķ Fin.val (x.injective c); dsimp at this; omega)
    · exact (o _ _ c).elim
    · exact (o _ _ c.symm).elim
    · exact ĸ (by have := ķ Fin.val (n c); dsimp at this; omega)
  refine ⟨⟨f, O⟩, by change f 0 = a; simpa [f] using E, ?_, ?_, λ i ↦ ?_⟩
  · change f (Ě (2 * r)) = b
    simp only [f, ł, Nat.mul_mod_right, dite_true]
    convert w using 1; congr 1; exact ĸ (by simp)
  · intro i; change G.Adj (f i.castSucc) (f i.succ); dsimp only [f]
    by_cases J : i.1 % 2 = 0
    · simp only [ŀ, Ł, Ņ J, ņ (show (i.1 + 1) % 2 ≠ 0 by omega)]
      have h := (ě (l ⟨i.1 / 2, by omega⟩)).2.1
      convert h using 1 <;> congr 1; exact ĸ (by simp; omega)
    · simp only [ŀ, Ł, ņ J, Ņ (show (i.1 + 1) % 2 = 0 by omega)]
      have h := (ě (l ⟨i.1 / 2, by omega⟩)).2.2.symm
      convert h using 1; congr 1; exact ĸ (by simp; omega)
  · change f i ∈ X ∪ Y; dsimp only [f]; split; exact ĭ _ (k _); exact Į _ (m _)

noncomputable def ã : ℝ := 1 / 1000000000000
def ä (m : ℕ) : ℕ := m / 100000
def å (m : ℕ) : ℕ := 12 * ä m + 24

lemma æ : 0 < ã := by norm_num [ã]

lemma ç [ē V]
    (c : È V) [Ë c]
    (W : É V) (m : ℕ) (Ŷ : 1000000000 ≤ m)
    (Ź : Fintype.card V = 4 * m)
    (R : Í W)
    (ρ : ∑ i, #(W i) = 4 * m)
    (α : ℝ) (hα : α ≤ ã)
    (g : ∀ i, (1 - α) * (m : ℝ) ≤ #(W i))
    (J : ∀ i j, i ≠ j → (1 - α) * (#(W i) : ℝ) * #(W j) ≤
      ∑ x ∈ W i, (#((W j).filter ((c (À i j)).Adj x)) : ℝ))
    (F : Î c)
    (β : ∀ k, ¬ Ė (2 * m) ⊑ c k) :
    ∃ K : É V, (∀ i, K i ⊆ W i) ∧ (Í K) ∧
      (∀ i, m ≤ #(K i) + å m) ∧ (∀ i, m / 2 + 8 ≤ #(K i)) ∧
      #(univ \ univ.biUnion K) ≤ å m ∧
      Ð c K := by
  classical
  let d := ä m; let e := å m
  have Ε : e = 12 * d + 24 := rfl
  have z : 1 ≤ d ∧ 1000 * e ≤ m ∧ m ≤ 200000 * d ∧ m / 2 + 2 * d + 2 + e ≤ m := by
    dsimp only [d, e, ä, å]; omega
  have χ : (m : ℝ) ≤ 200000 * d := by exact_mod_cast z.2.2.1
  have Ż : α * m ≤ d := by
    have ς := mul_le_mul_of_nonneg_right hα (ļ m)
    have U := mul_le_mul_of_nonneg_left χ æ.le
    dsimp only [ã] at *; nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have u i : #(W i) ≤ 2 * m := by
    have Β : #(W 0) + #(W 1) + #(W 2) + #(W 3) = 4 * m := by
      simpa [Fin.sum_univ_succ, add_assoc] using ρ
    have Γ : (#(W 0) : ℝ) + #(W 1) + #(W 2) + #(W 3) = 4 * m := by exact_mod_cast Β
    have ų := g 0; have ς := g 1; have U := g 2; have ζ := g 3
    have Ÿ : (#(W i) : ℝ) ≤ m + 3 * d := by fin_cases i <;> dsimp <;> nlinarith
    have ŵ : #(W i) ≤ m + 3 * d := by exact_mod_cast Ÿ
    omega
  let H (i j : Ĕ 4) := (W i).filter λ x ↦ d < #((W j).filter λ y ↦ ¬ (c (À i j)).Adj x y)
  have θ i j (l : i ≠ j) : #(H i j) ≤ d := by
    have ω : (∑ x ∈ W i, #((W j).filter ((c (À i j)).Adj x))) +
        ∑ x ∈ W i, #((W j).filter λ y ↦ ¬ (c (À i j)).Adj x y) = #(W i) * #(W j) := by
      rw [← Ň, sum_congr rfl λ x _ ↦ card_filter_add_card_filter_not _, Ŏ, ō]
    have γ : (m : ℝ) * m ≤ (200000 * d) * (200000 * d) := mul_le_mul χ χ (ļ m) (by positivity)
    have δ : (#(W i) : ℝ) ≤ 2 * m := by exact_mod_cast u i
    have ε : (#(W j) : ℝ) ≤ 2 * m := by exact_mod_cast u j
    have Δ : α * #(W i) * #(W j) ≤ (d : ℝ) * d := by
      have ς := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα (ļ #(W i))) (ļ #(W j))
      have U := mul_le_mul (mul_le_mul_of_nonneg_left δ æ.le) ε (ļ #(W j)) (mul_nonneg æ.le (by positivity))
      dsimp only [ã] at *; nlinarith only [ς, U, γ, mul_self_nonneg (d : ℝ)]
    have Y : (∑ x ∈ W i, (#((W j).filter λ y ↦ ¬ (c (À i j)).Adj x y) : ℝ)) ≤ d * d := by
      have h : ((∑ x ∈ W i, #((W j).filter ((c (À i j)).Adj x)) : ℕ) : ℝ) +
          ((∑ x ∈ W i, #((W j).filter λ y ↦ ¬ (c (À i j)).Adj x y) : ℕ) : ℝ) = #(W i) * #(W j) := by
        exact_mod_cast ω
      push_cast at h; nlinarith [J i j l]
    have Z : ∑ x ∈ W i, #((W j).filter λ y ↦ ¬ (c (À i j)).Adj x y) ≤ d * d := by exact_mod_cast Y
    have ι : #(H i j) * (d + 1) ≤ ∑ x ∈ W i, #((W j).filter λ y ↦ ¬ (c (À i j)).Adj x y) :=
      calc _ = ∑ _x ∈ H i j, (d + 1) := by simp
        _ ≤ ∑ x ∈ H i j, #((W j).filter λ y ↦ ¬ (c (À i j)).Adj x y) := sum_le_sum λ x o ↦ (ě o).2
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    by_contra! h; nlinarith [(Nat.mul_le_mul_right (d + 1) h).trans (ι.trans Z)]
  let B (i : Ĕ 4) := (univ.erase i).biUnion (H i)
  let L (i : Ĕ 4) := W i \ B i
  have O i : L i ⊆ W i := ĳ
  have Θ i : B i ⊆ W i := λ x o ↦ let ⟨_, _, Ψ⟩ := mem_biUnion.mp o; (ě Ψ).1
  have q i : #(W i) ≤ #(L i) + 3 * d := by
    have ς : #(B i) ≤ 3 * d :=
      (card_biUnion_le.trans (sum_le_sum λ j Ψ ↦ θ i j (Ne.symm (mem_erase.mp Ψ).1))).trans (by simp)
    have U := Ķ (Θ i); change #(L i) + #(B i) = #(W i) at U; omega
  have f i j (l : i ≠ j) : ĕ (L i) (L j) := (R i j l).mono (O i) (O j)
  have t i j (l : i ≠ j) x (o : x ∈ L i) :
      #((L j).filter λ y ↦ ¬ (c (À i j)).Adj x y) ≤ d := by
    refine (Ġ (filter_subset_filter _ (O j))).trans ?_
    by_contra! h
    exact (Ĥ o).2 (Ĭ ⟨j, ħ ⟨l.symm, ġ _⟩, Ĝ ⟨(Ĥ o).1, h⟩⟩)
  have n i : m / 2 + 2 * d + 2 ≤ #(L i) := by
    have Ž : (#(W i) : ℝ) ≤ #(L i) + 3 * d := by exact_mod_cast q i
    have Α : m ≤ #(L i) + 4 * d := by exact_mod_cast (by nlinarith [g i] : (m : ℝ) ≤ #(L i) + 4 * d)
    omega
  have ψ (p : Æ) : ∃ S : đ V, #S ≤ 2 ∧
      ∀ x ∈ L p.1.1 \ S, ∀ y ∈ L p.1.2.1 \ S, ¬ (c p.1.2.2).Adj x y := by
    by_cases μ : ∃ x ∈ L p.1.1, ∃ y ∈ L p.1.2.1, (c p.1.2.2).Adj x y
    · obtain ⟨a, ź, b, ż, Φ⟩ := μ
      refine ⟨{a, b}, (card_insert_le a {b}).trans (by simp), λ x o y I X ↦ ?_⟩
      have ν : x ≠ a := λ h ↦ (Ĥ o).2 (by simp [h])
      have ξ : y ≠ b := λ h ↦ (Ĥ I).2 (by simp [h])
      let r := m / 2; let s := m - 1 - r
      obtain ⟨Χ, Ι, Η⟩ := Å (ne_of_lt p.2.1) p.2.2
      obtain ⟨P, Λ, Μ, Ν, Ξ⟩ := â (c p.1.2.2) (L p.1.1) (L (Á p.1.2.2 p.1.1)) (d := d)
        (by dsimp [r]; omega : 1 ≤ r) (by have := n p.1.1; dsimp [r]; omega)
        (by have := n (Á p.1.2.2 p.1.1); dsimp [r]; omega)
        (f _ _ (Ã _ _).symm)
        (by simpa only [Ä] using t _ _ (Ã _ _).symm)
        (Ĥ o).1 ź ν
      obtain ⟨Q, Ο, Ρ, Τ, Υ⟩ := â (c p.1.2.2) (L p.1.2.1) (L (Á p.1.2.2 p.1.2.1)) (d := d)
        (by dsimp [r, s]; omega : 1 ≤ s) (by have := n p.1.2.1; dsimp [r, s]; omega)
        (by have := n (Á p.1.2.2 p.1.2.1); dsimp [r, s]; omega)
        (f _ _ (Ã _ _).symm)
        (by simpa only [Ä] using t _ _ (Ã _ _).symm)
        ż (Ĥ I).1 ξ.symm
      have φ : ĕ (L p.1.1 ∪ L (Á p.1.2.2 p.1.1)) (L p.1.2.1 ∪ L (Á p.1.2.2 p.1.2.1)) :=
        ĩ ⟨Ī ⟨f _ _ (ne_of_lt p.2.1), f _ _ Χ⟩,
          Ī ⟨f _ _ Ι, f _ _ Η⟩⟩
      have T := Ò (c p.1.2.2) P Q (by dsimp [r, s]; omega)
        (λ i j h ↦ ĝ φ (Ξ i) (h ▸ Υ j)) Ν Τ
        (by rw [Μ, Ο]; exact Φ) (by rw [Ρ, Λ]; exact X.symm)
      rw [show 2 * r + 2 * s + 2 = 2 * m by dsimp [r, s]; omega] at T
      exact β p.1.2.2 T
    · exact ⟨∅, by simp, λ x o y I X ↦ μ ⟨x, (Ĥ o).1, y, (Ĥ I).1, X⟩⟩
  choose S M v using ψ
  let E := univ.biUnion S
  have N p : S p ⊆ E := λ x o ↦ Ĭ ⟨p, ġ _, o⟩
  have η : #E ≤ 24 :=
    (card_biUnion_le.trans (sum_le_sum λ p _ ↦ M p)).trans (by simp [show Fintype.card Æ = 12 by decide])
  let K i := L i \ E
  have τ i : K i ⊆ W i := sdiff_subset.trans (O i)
  have w i : m ≤ #(K i) + e := by
    have ς := (Ġ (show L i ⊆ K i ∪ E from λ x o ↦ by by_cases h : x ∈ E; exact Į _ h; exact ĭ _ (ĥ ⟨o, h⟩))).trans (į ..)
    have U : (#(W i) : ℝ) ≤ #(K i) + 3 * d + 24 := by exact_mod_cast (by have := q i; omega : #(W i) ≤ #(K i) + 3 * d + 24)
    have ζ : (m : ℝ) ≤ #(K i) + 12 * d + 24 := by nlinarith [g i, Nat.cast_nonneg (α := ℝ) d]
    have Ŵ : m ≤ #(K i) + 12 * d + 24 := by exact_mod_cast ζ
    omega
  have Κ : #(univ \ univ.biUnion L) ≤ 12 * d := by
    have ς : ∑ i, #(W i) ≤ (∑ i, #(L i)) + 12 * d :=
      (sum_le_sum λ i _ ↦ q i).trans (by rw [Ň]; simp; omega)
    have U : #(univ.biUnion L) = ∑ i, #(L i) := card_biUnion λ i _ j _ l ↦ f i j l
    have ζ := Ķ (subset_univ (univ.biUnion L))
    rw [ŋ, Ź, U] at ζ; omega
  have υ : #(univ \ univ.biUnion K) ≤ e := by
    have ο : univ \ univ.biUnion K ⊆ (univ \ univ.biUnion L) ∪ E := λ x o ↦ by
      by_cases h : x ∈ E; · exact Į _ h
      refine ĭ _ (ĥ ⟨ġ _, λ ŷ ↦ ?_⟩)
      obtain ⟨i, _, ž⟩ := mem_biUnion.mp ŷ
      exact (Ĥ o).2 (Ĭ ⟨i, ġ _, ĥ ⟨ž, h⟩⟩)
    have := (Ġ ο).trans (į ..); omega
  refine ⟨K, τ, λ i j l ↦ (R i j l).mono (τ i) (τ j), w,
    λ i ↦ by have := w i; omega, υ, λ i j l x o y I ↦ ?_⟩
  obtain ⟨k, Ω⟩ := F x y λ Ε ↦ ĝ (f i j l) (Ĥ o).1 (Ε ▸ (Ĥ I).1)
  by_cases Ζ : k = À i j; · exact Ζ ▸ Ω
  by_cases κ : i < j
  · exact (v ⟨(i, j, k), κ, Ζ⟩ x (ĥ ⟨(Ĥ o).1, λ h ↦ (Ĥ o).2 (N _ h)⟩)
      y (ĥ ⟨(Ĥ I).1, λ h ↦ (Ĥ I).2 (N _ h)⟩) Ω).elim
  · exact (v ⟨(j, i, k), lt_of_le_of_ne (le_of_not_gt κ) l.symm, by rwa [Â]⟩ y
      (ĥ ⟨(Ĥ I).1, λ h ↦ (Ĥ I).2 (N _ h)⟩) x
      (ĥ ⟨(Ĥ o).1, λ h ↦ (Ĥ o).2 (N _ h)⟩) Ω.symm).elim

lemma è (G : Ē V) [Ê G]
    (X Y : đ V) {r d : ℕ} (t : 1 ≤ r) (E : r + 1 ≤ #X) (H : r + 2 * d + 1 ≤ #Y)
    (g : ĕ X Y) (c : ∀ x ∈ X, #(Y.filter λ y ↦ ¬ G.Adj x y) ≤ d)
    {a b : V} (z : a ∈ X) (o : b ∈ Y) (n : 2 ≤ #(X.filter (G.Adj b))) :
    ∃ p : Ĕ (2 * r + 2) ↪ V, p 0 = a ∧ p (Ě (2 * r + 1)) = b ∧
      (Ì G p) ∧ (∀ i, p i ∈ X ∪ Y) := by
  classical
  obtain ⟨w, q, k⟩ := Ģ (by omega : 1 < #(X.filter (G.Adj b))) a
  have F := ĵ o
  obtain ⟨p, m, l, u, f⟩ := â G X (Y.erase b) t E (by omega)
    (g.mono_right (Ĵ b Y))
    (λ x s ↦ (Ġ (filter_subset_filter _ (Ĵ b Y))).trans (c x s))
    z (ě q).1 k.symm
  have e : b ∉ Ę p := λ ⟨i, v⟩ ↦
    (Ħ (v ▸ f i)).elim (λ h ↦ ĝ g h o) (λ h ↦ (mem_erase.mp h).1 rfl)
  refine ⟨Fin.Embedding.snoc p e, by simpa using m, Fin.Embedding.snoc_last, λ i ↦ ?_, λ i ↦ ?_⟩
  · refine Fin.lastCases ?_ (λ j ↦ ?_) i
    · rw [Ľ, Fin.succ_last, ľ, l]; exact (ě q).2.symm
    · rw [Ľ, Fin.succ_castSucc, Ľ]; exact u j
  · refine Fin.lastCases (by rw [ľ]; exact Į _ o) (λ j ↦ ?_) i
    rw [Ľ]
    exact (Ħ (f j)).elim (ĭ _) λ h ↦ Į _ (mem_of_mem_erase h)

lemma é (G : Ē V) (U W : đ V) (d : ĕ U W)
    {k l m : ℕ} (f : k + l + 4 = 2 * m) (u v : V) (e : u ≠ v)
    (n : u ∉ U ∪ W) (g : v ∉ U ∪ W) (p : Ĕ (k + 1) ↪ V) (q : Ĕ (l + 1) ↪ V)
    (b : ∀ i, p i ∈ U) (a : ∀ i, q i ∈ W) (r : Ì G p) (o : Ì G q)
    (x : G.Adj u (p 0)) (w : G.Adj (p (Ě k)) v)
    (t : G.Adj v (q 0)) (s : G.Adj (q (Ě l)) u) : Ė (2 * m) ⊑ G := by
  have := Ó G p q u v
    (λ i j h ↦ ĝ d (b i) (h ▸ a j))
    (λ ⟨i, c⟩ ↦ n (ĭ _ (c ▸ b i))) (λ ⟨i, c⟩ ↦ g (ĭ _ (c ▸ b i)))
    (λ ⟨i, c⟩ ↦ n (Į _ (c ▸ a i))) (λ ⟨i, c⟩ ↦ g (Į _ (c ▸ a i)))
    e r o x w t s
  rwa [f] at this

lemma ê (G : Ē V) [Ê G]
    (A B C D : đ V) (m : ℕ) (Μ : 8 ≤ m)
    (β : m / 2 + 4 ≤ #A) (γ : m / 2 + 4 ≤ #B)
    (δ : m / 2 + 4 ≤ #C) (ε : m / 2 + 4 ≤ #D)
    (g : ĕ A B) (f : ĕ C D) (O : ĕ (A ∪ B) (C ∪ D))
    (j : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (h : ∀ c ∈ C, ∀ d ∈ D, G.Adj c d)
    (u v : V) (l : u ≠ v) (κ : u ∉ (A ∪ B) ∪ (C ∪ D)) (ξ : v ∉ (A ∪ B) ∪ (C ∪ D))
    (ν : Õ G A B C D u) (ρ : Õ G A B C D v) : Ė (2 * m) ⊑ G := by
  classical
  have N := @é V _ G (A ∪ B) (C ∪ D) O
  have e (E F K L : đ V) (Θ : m / 2 + 4 ≤ #E) (Ι : m / 2 + 4 ≤ #F)
      (Κ : m / 2 + 4 ≤ #K) (Λ : m / 2 + 4 ≤ #L)
      (W : ĕ E F) (U : ĕ K L)
      (η : ∀ a ∈ E, ∀ b ∈ F, G.Adj a b) (θ : ∀ c ∈ K, ∀ d ∈ L, G.Adj c d)
      (o : E ∪ F = A ∪ B) (n : K ∪ L = C ∪ D)
      (Τ : 2 ≤ #(E.filter (G.Adj u))) (Υ : 2 ≤ #(K.filter (G.Adj u)))
      (Ψ : 2 ≤ #(E.filter (G.Adj v))) (Ω : 2 ≤ #(K.filter (G.Adj v))) : Ė (2 * m) ⊑ G := by
    obtain ⟨Ν, T⟩ := ğ (by omega : 0 < #(E.filter (G.Adj u)))
    obtain ⟨Ζ, S, M⟩ := Ģ (by omega : 1 < #(E.filter (G.Adj v))) Ν
    obtain ⟨Ξ, Q⟩ := ğ (by omega : 0 < #(K.filter (G.Adj u)))
    obtain ⟨Η, P, J⟩ := Ģ (by omega : 1 < #(K.filter (G.Adj v))) Ξ
    let r := (m - 2) / 2; let s := m - 2 - r
    obtain ⟨p, τ, υ, φ, χ⟩ := â G E F (d := 0) (by omega : 1 ≤ r) (by omega) (by omega) W (Ô G E F η) (ě T).1 (ě S).1 M.symm
    obtain ⟨q, ψ, ω, Z, Y⟩ := â G K L (d := 0) (by omega : 1 ≤ s) (by omega) (by omega) U (Ô G K L θ) (ě P).1 (ě Q).1 J
    exact N (by omega) u v l κ ξ p q (λ i ↦ o ▸ χ i) (λ i ↦ n ▸ Y i) φ Z
      (τ ▸ (ě T).2) (υ ▸ (ě S).2.symm) (ψ ▸ (ě P).2) (ω ▸ (ě Q).2.symm)
  have k (u' v' : V) (ι : u' ≠ v') (μ : u' ∉ (A ∪ B) ∪ (C ∪ D)) (ο : v' ∉ (A ∪ B) ∪ (C ∪ D))
      (I : 1 ≤ #(A.filter (G.Adj u'))) (H : 1 ≤ #(C.filter (G.Adj u')))
      (y : 1 ≤ #(B.filter (G.Adj v'))) (x : 1 ≤ #(D.filter (G.Adj v'))) : Ė (2 * m) ⊑ G := by
    obtain ⟨a, X⟩ := ğ I; obtain ⟨b, R⟩ := ğ y
    obtain ⟨c, t⟩ := ğ H; obtain ⟨d, w⟩ := ğ x
    let r := (m - 3) / 2; let s := m - 3 - r
    have ζ : ∀ d ∈ D, ∀ c ∈ C, G.Adj d c := λ d w c t ↦ (h c t d w).symm
    obtain ⟨p, τ, υ, φ, χ⟩ := è G A B (d := 0) (by omega : 1 ≤ r) (by omega) (by omega) g (Ô G A B j) (ě X).1 (ě R).1
      (by rw [filter_eq_self.mpr λ z ς ↦ (j z ς _ (mem_filter.mp R).1).symm]; omega)
    obtain ⟨q, ψ, ω, Z, Y⟩ := è G D C (d := 0) (by omega : 1 ≤ s) (by omega) (by omega) f.symm (Ô G D C ζ) (ě w).1 (ě t).1
      (by rw [filter_eq_self.mpr λ z ς ↦ h _ (mem_filter.mp t).1 z ς]; omega)
    exact N (by omega) u' v' ι μ ο p q χ (λ i ↦ by simpa [Ŋ] using Y i) φ Z
      (τ ▸ (ě X).2) (υ ▸ (ě R).2.symm) (ψ ▸ (ě w).2) (ω ▸ (ě t).2.symm)
  rcases ν with ⟨I, H⟩ | ⟨Ο, Ρ⟩ <;> rcases ρ with ⟨Φ, Χ⟩ | ⟨y, x⟩
  · exact e A B C D β γ δ ε g f j h rfl rfl (by omega) (by omega) (by omega) (by omega)
  · exact k u v l κ ξ (by omega) (by omega) (by omega) (by omega)
  · exact k v u l.symm ξ κ (by omega) (by omega) (by omega) (by omega)
  · exact e B A D C γ β ε δ g.symm f.symm (λ b R a X ↦ (j a X b R).symm)
      (λ d w c t ↦ (h c t d w).symm) (union_comm ..) (union_comm ..) (by omega) (by omega) (by omega) (by omega)

lemma ë (c : È V) [Ë c]
    (W : É V) (m : ℕ) (w : 8 ≤ m) (a : ∀ i, m / 2 + 4 ≤ #(W i))
    (f : Í W)
    (b : Ð c W)
    (q : ∀ i, ¬ Ė (2 * m) ⊑ c i) (k : Ĕ 3 × Ĕ 2) (u v : V)
    (t : ∀ i, u ∉ W i) (s : ∀ i, v ∉ W i) (p : Ú c W k u) (n : Ú c W k v) : u = v := by
  by_contra o
  have d := Ø k
  have e (i j : Ĕ 4) (r : i ≠ j) := f _ _ λ h ↦ r (d h)
  refine q k.1 (ê (c k.1) _ _ _ _ m w (a _) (a _) (a _) (a _)
    (e 0 1 (by decide)) (e 2 3 (by decide))
    (ĩ ⟨Ī ⟨e 0 2 (by decide), e 0 3 (by decide)⟩,
      Ī ⟨e 1 2 (by decide), e 1 3 (by decide)⟩⟩)
    (λ x l y g ↦ by simpa only [(Ù k).1] using b _ _ (λ h ↦ (by decide : (0 : Ĕ 4) ≠ 1) (d h)) x l y g)
    (λ x l y g ↦ by simpa only [(Ù k).2] using b _ _ (λ h ↦ (by decide : (2 : Ĕ 4) ≠ 3) (d h)) x l y g)
    u v o (by simp [t]) (by simp [s]) p n)

lemma ì [ē V]
    (c : È V) [Ë c]
    (W : É V) (m : ℕ) (h : 8 ≤ m) (a : ∀ i, m / 2 + 4 ≤ #(W i))
    (d : Í W)
    (b : Ð c W)
    (f : ∀ i, ¬ Ė (2 * m) ⊑ c i) :
    #(univ.filter λ v ↦ (∀ i, v ∉ W i) ∧ ∃ k, Ú c W k v) ≤ 6 := by
  classical
  let S (k : Ĕ 3 × Ĕ 2) := univ.filter λ v ↦ (∀ i, v ∉ W i) ∧ Ú c W k v
  calc _ ≤ #(univ.biUnion S) := Ġ λ v e ↦
        let ⟨ho, k, hk⟩ := (ě e).2; Ĭ ⟨k, ġ _, Ĝ ⟨ġ _, ho, hk⟩⟩
    _ ≤ ∑ k, #(S k) := card_biUnion_le
    _ ≤ ∑ _k : Ĕ 3 × Ĕ 2, 1 := sum_le_sum λ k _ ↦ card_le_one.mpr λ u g v e ↦
        ë c W m h a d b f k u v (ě g).2.1 (ě e).2.1 (ě g).2.2 (ě e).2.2
    _ = 6 := by simp

def í (d a : Ĕ 4) : ℕ := if a = d then 2 else 1

def î (d : Ĕ 4) (L : Ç) : Prop :=
  ∃ (a b : Ĕ 4) (S T : đ (Ĕ 4)),
    a ≠ b ∧ ĕ S T ∧ #S = í d a ∧ #T = í d b ∧
    (∀ x ∈ S, L x b (À a b)) ∧
    (∀ x ∈ T, L x a (À a b))

def ï (d : Ĕ 4) (L : Ç) : Prop :=
  ∃ (a b : Ĕ 4) (S : đ (Ĕ 4)),
    a ≠ b ∧ À a b = 2 ∧ b ≠ d ∧ #S = í d a + 1 ∧
    ∀ x ∈ S, ¬ L x b 0 ∧ ¬ L x b 1

def ð (L : Ç) (x : Ĕ 4) : Prop :=
  (L x 0 0 ∧ L x 2 0) ∨ (L x 1 0 ∧ L x 3 0)

def ñ (L : Ç) (x : Ĕ 4) : Prop :=
  (L x 0 0 ∧ L x 3 0) ∨ (L x 1 0 ∧ L x 2 0)

def ò (L : Ç) (x : Ĕ 4) : Prop :=
  (L x 0 1 ∧ L x 1 1) ∨ (L x 2 1 ∧ L x 3 1)

def ó (L : Ç) (x : Ĕ 4) : Prop :=
  (L x 0 1 ∧ L x 3 1) ∨ (L x 1 1 ∧ L x 2 1)

lemma ô {d a b x y : Ĕ 4} {L : Ç}
    (g : L x b (À a b)) (f : L y a (À a b))
    (e : a ≠ b := by decide) (i : a ≠ d := by decide)
    (h : b ≠ d := by decide) (c : x ≠ y := by decide) :
    î d L :=
  ⟨a, b, {x}, {y}, e, by simpa using c, by simp [í, i], by simp [í, h], by simpa using g, by simpa using f⟩

lemma õ {d b x y z : Ĕ 4} {L : Ç}
    (i : L x b (À d b)) (h : L y b (À d b)) (g : L z d (À d b))
    (a : d ≠ b := by decide) (f : x ≠ y := by decide)
    (e : x ≠ z := by decide) (c : y ≠ z := by decide) :
    î d L :=
  ⟨d, b, {x, y}, {z}, a, by simp [Ne.symm e, Ne.symm c], by simp [í, f],
    by simp [í, Ne.symm a], by rintro u hu; rcases by simpa using hu with rfl | rfl <;> assumption, by simpa using g⟩

lemma ö (d : Ĕ 4) (L : Ç)
    (E : ∀ x a, L x a 0 ∨ L x a 1 ∨ L x a 2)
    (_ : L 0 0 0) (e : L 0 2 0) (f : L 1 0 0) (g : L 1 3 0)
    (u : ò L 2) (t : ó L 3) (F : ¬ ð L 1) (w : ¬ ñ L 0) (r : ¬ ò L 3) (s : ¬ ó L 2) :
    î d L ∨ ï d L := by
  classical
  by_cases h : î d L
  · exact Ĺ h
  right
  have c : d = 2 ∨ d = 3 := by
    fin_cases d
    · exact (h (ô (a:=2) (b:=3) (x:=1) (y:=0) g e)).elim
    · exact (h (ô (a:=2) (b:=3) (x:=1) (y:=0) g e)).elim
    · exact Ĺ rfl
    · exact ĺ rfl
  rcases u with ⟨p, v⟩ | ⟨j, o⟩ <;> rcases t with ⟨i, l⟩ | ⟨n, m⟩
  · rcases c with rfl | rfl
    · exact (h (ô (a:=1) (b:=3) (x:=3) (y:=2) l v)).elim
    · exact (h (ô (a:=1) (b:=2) (x:=1) (y:=3)
        ((E 1 2).resolve_left (λ q ↦ F (Ĺ ⟨f, q⟩)) |>.resolve_left (λ q ↦ h (ô (a:=0) (b:=2) (x:=1) (y:=3) q i)))
        ((E 3 1).resolve_left (λ q ↦ h (ô (a:=0) (b:=1) (x:=3) (y:=1) q f)) |>.resolve_left (λ q ↦ r (Ĺ ⟨i, q⟩))))).elim
  · rcases c with rfl | rfl
    · refine ⟨0, 3, {2, 3}, by decide, by decide, by decide, by decide, λ x k ↦ ?_⟩
      rcases by simpa using k with rfl | rfl
      · exact ⟨λ q ↦ h (õ (b:=3) (x:=2) (y:=1) (z:=0) q g e), λ q ↦ s (Ĺ ⟨p, q⟩)⟩
      · exact ⟨λ q ↦ h (õ (b:=3) (x:=3) (y:=1) (z:=0) q g e), λ q ↦ r (ĺ ⟨m, q⟩)⟩
    · exact (h (ô (a:=0) (b:=2) (x:=3) (y:=2) m p)).elim
  · rcases c with rfl | rfl
    · refine ⟨2, 1, {2, 3, 0}, by decide, by decide, by decide, by decide, λ x k ↦ ?_⟩
      rcases by simpa using k with rfl | rfl | rfl
      · exact ⟨λ q ↦ h (ô (a:=0) (b:=1) (x:=2) (y:=1) q f), λ q ↦ s (ĺ ⟨q, j⟩)⟩
      · exact ⟨λ q ↦ h (ô (a:=0) (b:=1) (x:=3) (y:=1) q f), λ q ↦ r (Ĺ ⟨i, q⟩)⟩
      · exact ⟨λ q ↦ w (ĺ ⟨q, e⟩), λ q ↦ h (ô (a:=1) (b:=3) (x:=3) (y:=0) l q)⟩
    · exact (h (ô (a:=0) (b:=2) (x:=2) (y:=3) j i)).elim
  · rcases c with rfl | rfl
    · exact (h (ô (a:=1) (b:=3) (x:=2) (y:=3) o n)).elim
    · refine ⟨2, 1, {2, 0}, by decide, by decide, by decide, by decide, λ x k ↦ ?_⟩
      rcases by simpa using k with rfl | rfl
      · exact ⟨λ q ↦ h (ô (a:=0) (b:=1) (x:=2) (y:=1) q f), λ q ↦ s (ĺ ⟨q, j⟩)⟩
      · exact ⟨λ q ↦ w (ĺ ⟨q, e⟩), λ q ↦ h (õ (b:=1) (x:=0) (y:=3) (z:=2) q n o)⟩


lemma ø (c : È V) [Ë c]
    (b : Î c)
    (a : Ï c)
    (W : đ V) (v : V) (l : v ∉ W) :
    #(W.filter ((c 0).Adj v)) + #(W.filter ((c 1).Adj v)) + #(W.filter ((c 2).Adj v)) = #W := by
  have f (i j : Ĕ 3) (d : i ≠ j) : ĕ (W.filter ((c i).Adj v)) (W.filter ((c j).Adj v)) :=
    Ğ λ w g m ↦ d (a i j v w (ě g).2 (ě m).2)
  have e : (W.filter ((c 0).Adj v) ∪ W.filter ((c 1).Adj v)) ∪ W.filter ((c 2).Adj v) = W := by
    ext w; simp only [mem_union, Ő]; constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro k; obtain ⟨i, g⟩ := b v w λ h ↦ l (h ▸ k); fin_cases i <;> tauto
  rw [← card_union_of_disjoint (f 0 1 (by decide)),
    ← card_union_of_disjoint (ĩ ⟨f 0 2 (by decide), f 1 2 (by decide)⟩), e]

lemma ù [ē V] (c : È V) [Ë c]
    (r : Î c)
    (m : Ï c)
    (W : É V) (a : ∀ i, 16 ≤ #(W i))
    (L : Í W) :
    let F := univ.filter λ v ↦ (∀ i, v ∉ W i) ∧ ∃ k, Ú c W k v
    ∃ T : É V, (∀ i, W i ⊆ T i) ∧ (Í T) ∧
      univ.biUnion T = univ \ F ∧
      (à c W T) ∧
      (∑ i, #(T i \ W i)) ≤ #(univ.filter λ v ↦ ∀ i, v ∉ W i) := by
  classical
  dsimp only
  let F := univ.filter λ v ↦ (∀ i, v ∉ W i) ∧ ∃ k, Ú c W k v
  let E := univ.filter λ v ↦ (∀ i, v ∉ W i) ∧ ∀ k, ¬ Ú c W k v
  have o (v : E) : ∃ i : Ĕ 4, ∀ j, j ≠ i → #((W j).filter λ w ↦ ¬ (c (À i j)).Adj v w) ≤ 12 := by
    obtain ⟨I, t⟩ := (ě v.2).2
    let d (b : Ĕ 4) (k : Ĕ 3) := #((W b).filter ((c k).Adj v))
    have e b : d b 0 + d b 1 + d b 2 = #(W b) := ø c r m (W b) v (I b)
    have ψ := a 0; have ω := a 1; have Z := a 2; have Y := a 3
    have S := e 0; have R := e 1; have Q := e 2; have P := e 3
    have X : ¬ ((4 ≤ d 0 0 ∧ 4 ≤ d 2 0) ∨ (4 ≤ d 1 0 ∧ 4 ≤ d 3 0)) := by simpa [d, Ú, Õ, Ö, Ō] using t (0, 0)
    have U : ¬ ((4 ≤ d 0 0 ∧ 4 ≤ d 3 0) ∨ (4 ≤ d 1 0 ∧ 4 ≤ d 2 0)) := by simpa [d, Ú, Õ, Ö, Ō] using t (0, 1)
    have τ : ¬ ((4 ≤ d 0 1 ∧ 4 ≤ d 1 1) ∨ (4 ≤ d 2 1 ∧ 4 ≤ d 3 1)) := by simpa [d, Ú, Õ, Ö, Ō] using t (1, 0)
    have υ : ¬ ((4 ≤ d 0 1 ∧ 4 ≤ d 3 1) ∨ (4 ≤ d 1 1 ∧ 4 ≤ d 2 1)) := by simpa [d, Ú, Õ, Ö, Ō] using t (1, 1)
    have φ : ¬ ((4 ≤ d 0 2 ∧ 4 ≤ d 1 2) ∨ (4 ≤ d 2 2 ∧ 4 ≤ d 3 2)) := by simpa [d, Ú, Õ, Ö, Ō] using t (2, 0)
    have χ : ¬ ((4 ≤ d 0 2 ∧ 4 ≤ d 2 2) ∨ (4 ≤ d 1 2 ∧ 4 ≤ d 3 2)) := by simpa [d, Ú, Õ, Ö, Ō] using t (2, 1)
    have N : ∃ i : Ĕ 4, ∀ j, j ≠ i → #(W j) ≤ d j (À i j) + 12 := by
      rcases (by omega : (d 0 0 ≤ 3 ∧ d 1 0 ≤ 3) ∨ (d 2 0 ≤ 3 ∧ d 3 0 ≤ 3)) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases (by omega : (d 0 1 ≤ 3 ∧ d 2 1 ≤ 3) ∨ (d 1 1 ≤ 3 ∧ d 3 1 ≤ 3)) with ⟨_, _⟩ | ⟨_, _⟩
      · exact ⟨3, λ b y ↦ by fin_cases b <;> first | exact (y rfl).elim | (dsimp [À]; omega)⟩
      · exact ⟨2, λ b y ↦ by fin_cases b <;> first | exact (y rfl).elim | (dsimp [À]; omega)⟩
      · exact ⟨1, λ b y ↦ by fin_cases b <;> first | exact (y rfl).elim | (dsimp [À]; omega)⟩
      · exact ⟨0, λ b y ↦ by fin_cases b <;> first | exact (y rfl).elim | (dsimp [À]; omega)⟩
    obtain ⟨i, l⟩ := N
    exact ⟨i, λ j u ↦ by have := l j u; have := ģ (s := W j) ((c (À i j)).Adj v); dsimp [d] at *; omega⟩
  choose g O using o
  let f (v : V) : Ĕ 4 := if p : v ∈ E then g ⟨v, p⟩ else 0
  let T (i : Ĕ 4) := W i ∪ E.filter (f · = i)
  have z {v} (p : v ∈ E) i : v ∉ W i := (ě p).2.1 i
  have n i : T i \ W i = E.filter (f · = i) := by
    ext v; simp only [T, mem_sdiff, mem_union, Ő]
    exact ⟨λ ⟨h, t⟩ ↦ h.resolve_left t, λ h ↦ ⟨ĺ h, z h.1 i⟩⟩
  refine ⟨T, λ _ ↦ subset_union_left, λ i j K ↦ Ğ λ v l x ↦ ?_, ?_, ?_, ?_⟩
  · rcases Ħ l with l | l <;> rcases Ħ x with x | x
    · exact ĝ (L i j K) l x
    · exact z (ě x).1 i l
    · exact z (ě l).1 j x
    · exact K ((ě l).2.symm.trans (ě x).2)
  · ext v; simp only [mem_biUnion, mem_univ, ŏ, mem_sdiff]; constructor
    · rintro ⟨i, l⟩ hF; obtain ⟨H, k, M⟩ := (ě hF).2
      exact (Ħ l).elim (H i) λ h ↦ (ě (ě h).1).2.2 k M
    · intro p
      by_cases H : ∀ i, v ∉ W i
      · exact ⟨f v, Į _ (Ĝ ⟨Ĝ ⟨ġ _, H, λ k M ↦ p (Ĝ ⟨ġ _, H, k, M⟩)⟩, rfl⟩)⟩
      · push Not at H; obtain ⟨i, l⟩ := H; exact ⟨i, ĭ _ l⟩
  · intro i v p j u; rw [n] at p; obtain ⟨q, rfl⟩ := ě p
    have J : j ≠ g ⟨v, q⟩ := by simpa only [f, Ņ q] using u
    simpa only [f, Ņ q] using O ⟨v, q⟩ j J
  · simp_rw [n]
    rw [show (∑ i : Ĕ 4, #(E.filter (f · = i))) = #E by simpa using sum_card_fiberwise_eq_card_filter E (univ : đ (Ĕ 4)) f]
    exact Ġ λ v p ↦ Ĝ ⟨ġ _, (ě p).2.1⟩

lemma ú {k : ℕ} (A : Ĕ k → đ V)
    (g : ∀ i, 2 * (i.1 + 1) ≤ #(A i)) :
    ∃ p : Ĕ (2 * k) ↪ V, ∀ j, p j ∈ A ⟨j.1 / 2, by omega⟩ := by
  classical
  let a (j : Ĕ (2 * k)) : Ĕ k := ⟨j.1 / 2, by omega⟩
  obtain ⟨p, f, b⟩ := (all_card_le_biUnion_card_iff_existsInjective' (λ j ↦ A (a j))).mp λ s ↦ by
    rcases s.eq_empty_or_nonempty with rfl | c; · simp
    let j := s.max' c
    have h : #s ≤ j.1 + 1 := by simpa only [Fin.card_Iic] using Ġ λ z d ↦ mem_Iic.mpr (s.le_max' z d)
    exact (show #s ≤ 2 * ((a j).1 + 1) by dsimp [a]; omega).trans
      ((g (a j)).trans (Ġ λ x e ↦ Ĭ ⟨j, s.max'_mem c, e⟩))
  exact ⟨⟨p, f⟩, b⟩

lemma û (A : đ V) {n : ℕ} (P : Ĕ n ↪ V)
    (R : V → Prop) [DecidablePred R] :
    #(A.filter R) ≤ #(A.filter λ a ↦ a ∉ Ę P ∧ R a) + n := by
  classical
  have b : A.filter R ⊆ (A.filter λ a ↦ a ∉ Ę P ∧ R a) ∪ univ.image P := λ a c ↦ by
    by_cases h : a ∈ Ę P
    · obtain ⟨i, rfl⟩ := h; exact Į _ (mem_image.mpr ⟨i, ġ _, rfl⟩)
    · exact ĭ _ (Ĝ ⟨(ě c).1, h, (ě c).2⟩)
  have h := (Ġ b).trans (į ..)
  rwa [card_image_of_injective _ P.injective, ŋ, Fintype.card_fin] at h

lemma ü (G : Ē V) [Ê G]
    (X Y A B S T : đ V) {m e t : ℕ} (Ε : 100 * e + 1000 ≤ m) (Ζ : t ≤ 2 * e + 1)
    (F : A ⊆ X) (E : B ⊆ Y) (τ : ĕ X Y)
    (Ι : ĕ S (X ∪ Y)) (Λ : ĕ T (X ∪ Y)) (δ : ĕ S T)
    (Β : #(X \ A) ≤ e) (Γ : #(Y \ B) ≤ e) (Κ : #S ≤ 6) (Μ : #T ≤ 6)
    (Ν : m + t ≤ #X + #S) (Ξ : m - t ≤ #Y + #T)
    (v : ∀ a ∈ A, ∀ z ∈ B, G.Adj a z)
    (Ω : ∀ x ∈ X \ A, #(B.filter λ z ↦ ¬ G.Adj x z) ≤ 12)
    (β : ∀ y ∈ Y \ B, #(A.filter λ a ↦ ¬ G.Adj y a) ≤ 12)
    (P : Ĕ (2 * t + 1) ↪ V) (γ : ∀ i, P i ∈ A)
    (L : Ì G P)
    (ε : ∀ x ∈ S, 2 * #S ≤ #(B.filter (G.Adj x)))
    (ζ : ∀ y ∈ T, 2 * #T ≤ #(A.filter λ a ↦ a ∉ Ę P ∧ G.Adj y a)) :
    Ė (2 * m) ⊑ G := by
  classical
  have J (U W : đ V) (ς : ĕ U W) :
      ∃ f : Ĕ (#U + #W) ↪ V, (∀ i, i.1 < #U → f i ∈ U) ∧ (∀ i, #U ≤ i.1 → f i ∈ W) ∧ ∀ i, f i ∈ U ∪ W := by
    let u := U.equivFin.symm; let w := W.equivFin.symm
    let f (i : Ĕ (#U + #W)) : V := if h : i.1 < #U then (u ⟨i.1, h⟩).1 else (w ⟨i.1 - #U, by omega⟩).1
    have Ρ : ė f := λ i j c ↦ by
      dsimp only [f] at c; split at c <;> split at c
      · have := ķ Fin.val (u.injective (Subtype.ext c)); exact ĸ this
      · exact (ĝ ς (u _).2 (c.symm ▸ (w _).2)).elim
      · exact (ĝ ς (u _).2 (c ▸ (w _).2)).elim
      · exact ĸ (by have := ķ Fin.val (w.injective (Subtype.ext c)); dsimp at this; omega)
    exact ⟨⟨f, Ρ⟩, λ i g ↦ by change f i ∈ U; simp [f, g], λ i g ↦ by change f i ∈ W; simp [f, show ¬ i.1 < #U by omega],
      λ i ↦ by change f i ∈ U ∪ W; dsimp only [f]; split; exact ĭ _ (u _).2; exact Į _ (w _).2⟩
  let k := #S + #(X \ A); let l := #T + #(Y \ B); let b := m - t - k - l
  have Η := Ķ F; have Θ := Ķ E
  have Ο : 2 ≤ b := by omega
  have Τ : k ≤ b := by omega
  have Υ : l + 1 ≤ b := by omega
  have O : b + l + 2 * t ≤ #A := by omega
  have N : b + k ≤ #B := by omega
  have ⟨hSX, hSY⟩ := disjoint_union_right.mp Ι
  have ⟨hTX, hTY⟩ := disjoint_union_right.mp Λ
  obtain ⟨x, κ, ι, Φ⟩ := J S (X \ A) (hSX.mono_right ĳ)
  obtain ⟨y, ν, μ, Χ⟩ := J T (Y \ B) (hTY.mono_right ĳ)
  have n : ĕ (X ∪ S) (Y ∪ T) :=
    ĩ ⟨Ī ⟨τ, hTX.symm⟩, Ī ⟨hSY, δ⟩⟩
  have ψ i : x i ∈ X ∪ S := (Ħ (Φ i)).elim (Į _) λ h ↦ ĭ _ (Ĥ h).1
  have ω i : y i ∈ Y ∪ T := (Ħ (Χ i)).elim (Į _) λ h ↦ ĭ _ (Ĥ h).1
  obtain ⟨ξ, φ⟩ := ú (λ i ↦ B.filter (G.Adj (x i))) λ i ↦ by
    by_cases g : i.1 < #S
    · exact (by omega : 2 * (i.1 + 1) ≤ 2 * #S).trans (ε _ (κ i g))
    · have := Ω _ (ι i (by omega)); have := ģ (s := B) (G.Adj (x i)); have := i.2; omega
  obtain ⟨ρ, M⟩ := ú (λ i ↦ A.filter λ a ↦ a ∉ Ę P ∧ G.Adj (y i) a) λ i ↦ by
    by_cases g : i.1 < #T
    · exact (by omega : 2 * (i.1 + 1) ≤ 2 * #T).trans (ζ _ (ν i g))
    · have := β _ (μ i (by omega)); have := ģ (s := A) (G.Adj (y i))
      have := û A P (G.Adj (y i)); have := i.2; omega
  let ο : Ĕ (2 * k) ↪ B := ⟨λ i ↦ ⟨ξ i, (ě (φ i)).1⟩, λ _ _ h ↦ ξ.injective (ķ Subtype.val h)⟩
  let K : Ĕ (2 * l) ↪ A := ⟨λ i ↦ ⟨ρ i, (ě (M i)).1⟩, λ _ _ h ↦ ρ.injective (ķ Subtype.val h)⟩
  let Ψ : Ĕ (2 * t + 1) ↪ A := ⟨λ i ↦ ⟨P i, γ i⟩, λ _ _ h ↦ P.injective (ķ Subtype.val h)⟩
  let U : Ĕ (2 * t + 1 + 2 * l) ↪ A := finSumFinEquiv.symm.toEmbedding.trans
    ⟨Sum.elim Ψ K, Ψ.injective.sumElim K.injective λ i j c ↦ (ě (M j)).2.1 ⟨i, ķ Subtype.val c⟩⟩
  obtain ⟨r, χ⟩ := á (show 2 * t + 1 + 2 * l ≤ b + l + 2 * t by omega) U (by simpa using O)
  obtain ⟨H, θ⟩ := á (show 2 * k ≤ b + k by omega) ο (by simpa using N)
  let p : Ĕ (b + l + 2 * t) ↪ V := ⟨λ i ↦ (r i).1, Subtype.val_injective.comp r.injective⟩
  let q : Ĕ (b + k) ↪ V := ⟨λ i ↦ (H i).1, Subtype.val_injective.comp H.injective⟩
  have Z (i : Ĕ (2 * t + 1)) : p ⟨i.1, by omega⟩ = P i := by
    have c := χ (Fin.castAdd (2 * l) i)
    have d : Fin.castLE (show 2 * t + 1 + 2 * l ≤ b + l + 2 * t by omega) (Fin.castAdd (2 * l) i) = ⟨i.1, by omega⟩ := ĸ rfl
    rw [d] at c; exact ķ Subtype.val (by simpa [U] using c : r _ = Ψ i)
  have R (i : Ĕ (2 * l)) : p ⟨2 * t + 1 + i.1, by omega⟩ = ρ i := by
    have c := χ (Fin.natAdd (2 * t + 1) i)
    have d : Fin.castLE (show 2 * t + 1 + 2 * l ≤ b + l + 2 * t by omega) (Fin.natAdd (2 * t + 1) i) = ⟨2 * t + 1 + i.1, by omega⟩ := ĸ rfl
    rw [d] at c; exact ķ Subtype.val (by simpa [U] using c : r _ = K i)
  have Q (i : Ĕ (2 * k)) : q ⟨i.1, by omega⟩ = ξ i := ķ Subtype.val (θ i)
  rw [show m = b + k + l + t by omega]
  exact Ü G Ο Τ Υ p q x y
    (λ i j c ↦ ĝ (τ.mono F E) (r i).2 ((show (r i).1 = (H j).1 from c).symm ▸ (H j).2))
    (λ i j c ↦ (Ħ (Φ j)).elim (λ h ↦ ĝ hSX h (F (c ▸ (r i).2))) λ h ↦ (Ĥ h).2 (c ▸ (r i).2))
    (λ i j c ↦ ĝ n (ĭ _ (F (c ▸ (r i).2))) (ω j))
    (λ i j c ↦ ĝ n (ψ j) (ĭ _ (E (c ▸ (H i).2))))
    (λ i j c ↦ (Ħ (Χ j)).elim (λ h ↦ ĝ hTY h (E (c ▸ (H i).2))) λ h ↦ (Ĥ h).2 (c ▸ (H i).2))
    (λ i j c ↦ ĝ n (ψ i) (c.symm ▸ ω j))
    (λ i j ↦ v _ (r i).2 _ (H j).2)
    (λ i j η Δ ↦ by rw [Z ⟨i.1, by omega⟩, Z ⟨j.1, by omega⟩]; convert L ⟨i.1, by omega⟩ using 1; congr 1; congr 1; exact ĸ η)
    (λ j i g ↦ by
      have o : i.1 < 2 * k := by have := j.2; omega
      rw [Q ⟨i.1, o⟩]; simpa only [show (⟨i.1 / 2, by omega⟩ : Ĕ k) = j from Fin.ext (by dsimp; omega)] using (ě (φ ⟨i.1, o⟩)).2)
    (λ j i g ↦ by
      have o : i.1 - (2 * t + 1) < 2 * l := by have := j.2; rcases g with g | g <;> omega
      have I : 2 * t + 1 + (i.1 - (2 * t + 1)) = i.1 := by rcases g with g | g <;> omega
      have υ := R ⟨i.1 - (2 * t + 1), o⟩
      have d : (⟨2 * t + 1 + (i.1 - (2 * t + 1)), I.symm ▸ i.2⟩ : Ĕ (b + l + 2 * t)) = i := ĸ I
      rw [d] at υ
      rw [υ]; simpa only [show (⟨(i.1 - (2 * t + 1)) / 2, by omega⟩ : Ĕ l) = j from Fin.ext (by dsimp; rcases g with g | g <;> omega)] using (ě (M ⟨i.1 - (2 * t + 1), o⟩)).2.2)

lemma ý (G : Ē V) [Ê G]
    (B : đ V) (l : B.Nonempty) : ∀ k, (∀ v ∈ B, k ≤ #(B.filter (G.Adj v))) →
    ∃ p : Ĕ (k + 1) ↪ V, (∀ j, p j ∈ B) ∧ Ì G p
  | 0, _ => let ⟨v, e⟩ := l; ⟨⟨λ _ ↦ v, λ _ _ _ ↦ ĸ (by omega)⟩, λ _ ↦ e, λ j ↦ j.elim0⟩
  | k + 1, hd => by
    obtain ⟨p, b, f⟩ := ý G B l k λ v e ↦ Nat.le_of_succ_le (hd v e)
    have g : #(B.filter (G.Adj (p (Ě k))) ∩ univ.image p) ≤ k := by
      have o := Ġ (show B.filter (G.Adj (p (Ě k))) ∩ univ.image p ⊆ (univ.image p).erase (p (Ě k)) from
        λ w c ↦ ħ ⟨λ h ↦ G.ne_of_adj (ě (mem_inter.mp c).1).2 h.symm, (mem_inter.mp c).2⟩)
      have n := card_erase_of_mem (mem_image_of_mem p (ġ (Ě k)))
      rw [card_image_of_injective _ p.injective, ŋ, Fintype.card_fin] at n; omega
    obtain ⟨w, c⟩ := ğ (by have := card_sdiff_add_card_inter (B.filter (G.Adj (p (Ě k)))) (univ.image p); have := hd _ (b (Ě k)); omega : 0 < #(B.filter (G.Adj (p (Ě k))) \ univ.image p))
    obtain ⟨a, d⟩ := Ĥ c
    refine ⟨Fin.Embedding.snoc p λ ⟨i, m⟩ ↦ d (mem_image.mpr ⟨i, ġ _, m⟩),
      Fin.lastCases (by simpa using (ě a).1) λ j ↦ by simpa using b j,
      Fin.lastCases (by rw [Ľ, Fin.succ_last, ľ]; exact (ě a).2)
        λ j ↦ by rw [Ľ, Fin.succ_castSucc, Ľ]; exact f j⟩

lemma þ (G : Ē V) [Ê G]
    (k : ℕ) : ∀ n (A : đ V), #A = n →
    (¬ ∃ p : Ĕ (k + 1) ↪ V, (∀ j, p j ∈ A) ∧ Ì G p) →
    ∑ v ∈ A, #(A.filter (G.Adj v)) ≤ 2 * k * #A
  | 0, A, hA, _ => by simp [card_eq_zero.mp hA]
  | n + 1, A, hA, hno => by
    by_cases a : ∀ v ∈ A, k ≤ #(A.filter (G.Adj v))
    · exact (hno (ý G A (ğ (by omega)) k a)).elim
    push Not at a; obtain ⟨v, b, l⟩ := a
    let B := A.erase v
    have o : #B = n := by rw [card_erase_of_mem b, hA]; omega
    have s := þ G k n B o λ ⟨p, i, g⟩ ↦ hno ⟨p, λ j ↦ mem_of_mem_erase (i j), g⟩
    have d : ∑ x ∈ A, #(A.filter (G.Adj x)) = #(A.filter (G.Adj v)) + ∑ x ∈ B, #(A.filter (G.Adj x)) :=
      (add_sum_erase A _ b).symm
    have f : ∑ x ∈ B, #(A.filter (G.Adj x)) = ∑ x ∈ B, #(B.filter (G.Adj x)) + #(A.filter (G.Adj v)) := by
      have r x (_ : x ∈ B) : #(A.filter (G.Adj x)) = #(B.filter (G.Adj x)) + if G.Adj x v then 1 else 0 := by
        rw [show A.filter (G.Adj x) = B.filter (G.Adj x) ∪ if G.Adj x v then {v} else ∅ by
          ext y; by_cases c : y = v <;> by_cases e : G.Adj x v <;> simp [B, c, b, e], card_union_of_disjoint] <;> split_ifs <;> simp [B]
      rw [sum_congr rfl r, Ň]; congr 1
      have q : #(B.filter (G.Adj v)) = #(A.filter (G.Adj v)) := by
        congr 1; ext y; simp only [B, Ő, mem_erase]
        exact ⟨λ ⟨⟨_, c⟩, h⟩ ↦ ⟨c, h⟩, λ ⟨c, h⟩ ↦ ⟨⟨λ m ↦ G.ne_of_adj h m.symm, c⟩, h⟩⟩
      rw [← q, card_filter]; exact sum_congr rfl λ x _ ↦ by simp only [G.adj_comm]
    have : #A = #B + 1 := by omega
    nlinarith

lemma ÿ [ē V]
    (c : È V) [Ë c]
    (W T : É V) (F : đ V) {m e : ℕ}
    (Ρ : 100 * (e + 6) + 1000 ≤ m)
    (s : Î c)
    (u : Ï c)
    (H : ∀ j, W j ⊆ T j) (O : Í T)
    (U : ∀ i, ĕ F (T i)) (θ : #F ≤ 6)
    (τ : (∑ j, #(T j)) + #F = 4 * m)
    (o : ∀ j, m ≤ #(W j) + e) (g : ∀ j, #(T j \ W j) ≤ e)
    (M : Ð c W)
    (r : à c W T)
    (a : Ĕ 4) (β : m ≤ #(T a)) (E : ∀ i : Ĕ 3, #(T (Á i a)) < m) :
    ∃ i, Ė (2 * m) ⊑ c i := by
  classical
  let d (i : Ĕ 3) := m - #(T (Á i a))
  let f := #(T a) - m
  have l i : d i ≤ e := by have := o (Á i a); have := Ġ (H (Á i a)); dsimp [d]; omega
  have b i : #(T (Á i a)) + d i = m := by have := E i; dsimp [d]; omega
  have κ : d 0 + d 1 + d 2 = f + #F := by
    have : #(T a) + #(T (Á 0 a)) + #(T (Á 1 a)) + #(T (Á 2 a)) = ∑ j, #(T j) := by
      fin_cases a <;> simp [Á, ń] <;> omega
    have := b 0; have := b 1; have := b 2; dsimp [f]; omega
  have K : ∃ i, ∃ p : Ĕ (2 * d i + 1) ↪ V, (∀ j, p j ∈ W a) ∧ Ì (c i) p := by
    by_contra φ
    have ο (i : Ĕ 3) := þ (c i) (2 * d i) #(W a) (W a) rfl λ h ↦ φ ⟨i, h⟩
    have χ : #(W a) * (#(W a) - 1) ≤ ∑ i : Ĕ 3, ∑ v ∈ W a, #((W a).filter ((c i).Adj v)) := by
      rw [Finset.sum_comm]
      calc _ = ∑ v ∈ W a, #((W a).erase v) := by rw [sum_congr rfl λ v J ↦ card_erase_of_mem J, Ŏ, ō]
        _ ≤ _ := sum_le_sum λ v J ↦ (Ġ λ w ν ↦ by
              obtain ⟨i, γ⟩ := s v w (ne_of_mem_erase ν).symm
              exact Ĭ ⟨i, ġ _, Ĝ ⟨mem_of_mem_erase ν, γ⟩⟩).trans card_biUnion_le
    have := ο 0; have := ο 1; have := ο 2; have := l 0; have := l 1; have := l 2; have := o a
    have δ : 4 * (d 0 + d 1 + d 2) < #(W a) - 1 := by omega
    rw [Fin.sum_univ_three] at χ; nlinarith
  obtain ⟨i, P, R, ι⟩ := K
  have n (j : Ĕ 3) (t : ℕ) (Υ : t ≤ 2 * e) (Q : Ĕ (2 * t + 1) ↪ V) (ξ : ∀ k, Q k ∈ W a)
      (Φ : Ì (c j) Q) (S : đ V) (I : S ⊆ F)
      (Ψ : m + t ≤ #(T a)) (Ω : m - t ≤ #(T (Á j a)) + #S)
      (ψ : ∀ v ∈ S, 10 * (e + 6) + 10 ≤ #((W a).filter ((c j).Adj v))) : Ė (2 * m) ⊑ c j :=
    ü (c j) (T a) (T (Á j a)) (W a) (W (Á j a)) ∅ S (by omega) (by omega)
      (H a) (H _) (O _ _ (Ã j a).symm) (by simp)
      (Ī ⟨(U a).mono_left I, (U _).mono_left I⟩) (by simp)
      (g a) (g _) (by simp) ((Ġ I).trans θ) (by simpa using Ψ) Ω
      (by simpa only [Ä] using M a _ (Ã j a).symm)
      (λ x ζ ↦ by simpa only [Ä] using r a x ζ _ (Ã j a))
      (λ y η ↦ by simpa only [show À (Á j a) a = j by rw [Â, Ä]] using r _ y η a (Ã j a).symm)
      Q ξ Φ (by simp) λ v J ↦ by
        have := ψ v J; have := û (W a) Q ((c j).Adj v); have := (Ġ I).trans θ; omega
  by_cases ω : d i ≤ f
  · exact ⟨i, n i (d i) (by have := l i; omega) P R ι ∅ (empty_subset F) (by dsimp [f] at *; omega)
      (by have := b i; simp; omega) (by simp)⟩
  · have Z (v : F) : ∃ j : Ĕ 3, 10 * (e + 6) + 10 ≤ #((W a).filter ((c j).Adj v)) := by
      have Τ := ø c s u (W a) v λ h ↦ ĝ (U a) v.2 (H a h)
      have := o a
      by_contra! L; have := L 0; have := L 1; have := L 2; omega
    choose υ N using Z
    let X (v : V) : Ĕ 3 := if J : v ∈ F then υ ⟨v, J⟩ else 0
    let S (j : Ĕ 3) := F.filter (X · = j)
    have Χ : #(S 0) + #(S 1) + #(S 2) = #F := by
      simpa [S, Fin.sum_univ_three, add_assoc] using sum_card_fiberwise_eq_card_filter F (univ : đ (Ĕ 3)) X
    let q (j : Ĕ 3) := if j = i then d j - f else d j
    have ε : q 0 + q 1 + q 2 = #F := by fin_cases i <;> simp [q] at ω ⊢ <;> omega
    have ρ : ∃ j, q j ≤ #(S j) := by by_contra! L; have := L 0; have := L 1; have := L 2; omega
    obtain ⟨j, μ⟩ := ρ
    have z (j : Ĕ 3) v (J : v ∈ S j) : 10 * (e + 6) + 10 ≤ #((W a).filter ((c j).Adj v)) := by
      obtain ⟨Y, rfl⟩ := ě J; simpa [X, Y] using N ⟨v, Y⟩
    by_cases ς : j = i
    · subst j
      let Q : Ĕ (2 * f + 1) ↪ V := (Fin.castLEEmb (by omega : 2 * f + 1 ≤ 2 * d i + 1)).trans P
      exact ⟨i, n i f (by have := l i; omega) Q (λ k ↦ R _) (λ k ↦ ι ⟨k.1, by omega⟩) (S i) (filter_subset _ _)
        (by dsimp [f]; omega) (by have := b i; simp [q] at μ; omega) (z i)⟩
    · let Q : Ĕ 1 ↪ V := ⟨λ _ ↦ P 0, λ _ _ _ ↦ ĸ (by omega)⟩
      exact ⟨j, n j 0 (by omega) Q (λ _ ↦ R 0) (λ k ↦ k.elim0) (S j) (filter_subset _ _)
        (by simpa using β) (by have := b j; simp [q, ς] at μ; omega) (z j)⟩

lemma Ā (G : Ē V) {k : ℕ} {S : đ V}
    (p : Ĕ (k + 1) ↪ V) (a : V) (e : a ∉ S) (b : ∀ i, p i ∈ S)
    (c : Ì G p) (f : G.Adj a (p 0)) :
    ∃ q : Ĕ (k + 2) ↪ V, q 0 = a ∧ q (Ě (k + 1)) = p (Ě k) ∧
      (Ì G q) ∧ (∀ i, q i ∈ insert a S) :=
  ⟨Fin.Embedding.cons p λ ⟨i, d⟩ ↦ e (d ▸ b i), rfl, rfl,
    Fin.cases f c, Fin.cases (mem_insert_self ..) λ j ↦ mem_insert_of_mem (b j)⟩

lemma ā (G : Ē V) {k : ℕ} (A B : đ V)
    (b : ĕ A B) (c : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    (u z a : V) (e : u ∈ A) (d : z ∈ B) (f : a ∈ A) (l : a ≠ u)
    (p : Ĕ (k + 1) ↪ V) (j : ∀ i, p i ∈ (A \ {a, u}) ∪ B.erase z)
    (M : Ì G p) (g : G.Adj u (p 0)) :
    ∃ q : Ĕ (k + 4) ↪ V, q 0 = a ∧ q (Ě (k + 3)) = p (Ě k) ∧
      (Ì G q) ∧ (∀ i, q i ∈ A ∪ B) := by
  have P : u ∉ (A \ {a, u}) ∪ B.erase z := λ h ↦ by
    rcases Ħ h with h | h; · simp at h
    · exact ĝ b e (Ĵ _ _ h)
  obtain ⟨L, I, H, F, E⟩ := Ā G p u P j M g
  have O : z ∉ insert u ((A \ {a, u}) ∪ B.erase z) := λ h ↦ by
    rcases Ĩ h with rfl | h; · exact ĝ b e d
    rcases Ħ h with h | h; · exact ĝ b (ĳ h) d
    · exact notMem_erase _ _ h
  obtain ⟨K, w, v, t, s⟩ := Ā G L z O E F (by rw [I]; exact (c u e z d).symm)
  have N : a ∉ insert z (insert u ((A \ {a, u}) ∪ B.erase z)) := λ h ↦ by
    rcases Ĩ h with rfl | h; · exact ĝ b f d
    rcases Ĩ h with h | h; · exact l h
    rcases Ħ h with h | h; · simp at h
    · exact ĝ b f (Ĵ _ _ h)
  obtain ⟨J, r, o, n, m⟩ := Ā G K a N s t (by rw [w]; exact c a f z d)
  refine ⟨J, r, o.trans (v.trans H), n, λ i ↦ ?_⟩
  rcases Ĩ (m i) with h | h; · exact h ▸ ĭ _ f
  rcases Ĩ h with h | h; · exact h ▸ Į _ d
  rcases Ĩ h with h | h; · exact h ▸ ĭ _ e
  exact mem_union.mpr ((Ħ h).imp (λ h ↦ ĳ h) (λ h ↦ Ĵ _ _ h))

lemma Ă (G : Ē V) [Ê G] (A B : đ V)
    {r : ℕ} (N : 1 ≤ r) (S : r + 5 ≤ #A) (R : r + 2 ≤ #B)
    (e : ĕ A B) (c : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    (u v a b : V) (M : u ∈ A) (L : v ∈ A) (Q : a ∈ A) (P : b ∈ A)
    (f : G.Adj u v) (g : a ≠ u) (n : a ≠ v) (m : b ≠ u) (l : b ≠ v) (o : a ≠ b) :
    ∃ p : Ĕ (2 * r + 4) ↪ V, p 0 = a ∧ p (Ě (2 * r + 3)) = b ∧
      (Ì G p) ∧ (∀ i, p i ∈ A ∪ B) := by
  classical
  obtain ⟨z, w⟩ := ğ (by omega : 0 < #B)
  have W := card_le_card_sdiff_add_card (s := A) (t := {a, u})
  have U := (card_pair g).le
  have T := ĵ w
  obtain ⟨p, k, j, O, h⟩ := â G (A \ {a, u}) (B.erase z) (d := 0) N (by omega)
    (by simp; omega) (e.mono ĳ (Ĵ _ _))
    (Ô G _ _ λ x K y J ↦ c x (ĳ K) y (Ĵ _ _ J))
    (by simp [L, n.symm, f.ne.symm] : v ∈ A \ {a, u}) (by simp [P, o.symm, m] : b ∈ A \ {a, u}) l.symm
  obtain ⟨q, I, H, F, E⟩ := ā G A B e c u z a M w Q g p h O (by simpa [k] using f)
  exact ⟨q, I, H.trans j, F, E⟩

lemma ă (G : Ē V) [Ê G] (A B : đ V)
    {r : ℕ} (Q : 1 ≤ r) (T : r + 5 ≤ #A) (S : r + 5 ≤ #B)
    (e : ĕ A B) (c : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    (u v a b : V) (g : u ∈ A) (P : v ∈ A) (k : a ∈ B) (L : b ∈ B) (f : G.Adj u v) (s : a ≠ b) :
    ∃ p : Ĕ (2 * r + 4) ↪ V, p 0 = a ∧ p (Ě (2 * r + 3)) = b ∧
      (Ì G p) ∧ (∀ i, p i ∈ A ∪ B) := by
  classical
  have W := ĵ g; have U := ĵ k
  have j : 2 ≤ #((A.erase u).filter (G.Adj b)) := by
    rw [filter_eq_self.mpr λ x l ↦ (c x (erase_subset _ _ l) b L).symm]; omega
  obtain ⟨p, q, o, R, n⟩ := è G (A.erase u) (B.erase a) (d := 0) Q (by omega)
    (by simp; omega) (e.mono (Ĵ _ _) (Ĵ _ _))
    (Ô G _ _ λ x l y O ↦ c x (Ĵ _ _ l) y (Ĵ _ _ O))
    (ħ ⟨f.ne.symm, P⟩) (ħ ⟨s.symm, L⟩) j
  have m : u ∉ A.erase u ∪ B.erase a := λ h ↦ (Ħ h).elim (notMem_erase _ _) λ h ↦ ĝ e g (Ĵ _ _ h)
  obtain ⟨N, K, J, I, H⟩ := Ā G p u m n R (by simpa [q] using f)
  have t : a ∉ insert u (A.erase u ∪ B.erase a) := λ h ↦ by
    rcases Ĩ h with rfl | h; · exact ĝ e g k
    exact (Ħ h).elim (λ h ↦ ĝ e (Ĵ _ _ h) k) (notMem_erase _ _)
  obtain ⟨M, F, E, z, w⟩ := Ā G N a t H I (by rw [K]; exact (c u g a k).symm)
  refine ⟨M, F, E.trans (J.trans o), z, λ i ↦ ?_⟩
  rcases Ĩ (w i) with h | h; · exact h ▸ Į _ k
  rcases Ĩ h with h | h; · exact h ▸ ĭ _ g
  exact mem_union.mpr ((Ħ h).imp (λ h ↦ Ĵ _ _ h) (λ h ↦ Ĵ _ _ h))

lemma Ą (G : Ē V) [Ê G] (A B : đ V)
    {r : ℕ} (N : 1 ≤ r) (R : r + 5 ≤ #A) (Q : r + 5 ≤ #B)
    (e : ĕ A B) (c : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    (u v a b : V) (M : u ∈ A) (L : v ∈ A) (P : a ∈ A) (E : b ∈ B)
    (f : G.Adj u v) (h : a ≠ u) (o : a ≠ v) :
    ∃ p : Ĕ (2 * r + 5) ↪ V, p 0 = a ∧ p (Ě (2 * r + 4)) = b ∧
      (Ì G p) ∧ (∀ i, p i ∈ A ∪ B) := by
  classical
  obtain ⟨z, w, j⟩ := Ģ (by omega : 1 < #B) b
  have U := card_le_card_sdiff_add_card (s := A) (t := {a, u})
  have T := (card_pair h).le
  have S := ĵ w
  have g : 2 ≤ #((A \ {a, u}).filter (G.Adj b)) := by
    rw [filter_eq_self.mpr λ x k ↦ (c x (sdiff_subset k) b E).symm]; omega
  obtain ⟨p, n, m, O, l⟩ := è G (A \ {a, u}) (B.erase z) (d := 0) N (by omega)
    (by simp; omega) (e.mono ĳ (Ĵ _ _))
    (Ô G _ _ λ x k y K ↦ c x (ĳ k) y (Ĵ _ _ K))
    (by simp [L, o.symm, f.ne.symm] : v ∈ A \ {a, u}) (ħ ⟨j.symm, E⟩) g
  obtain ⟨q, J, I, H, F⟩ := ā G A B e c u z a M w P h p l O (by simpa [n] using f)
  exact ⟨q, J, I.trans m, H, F⟩

lemma ą (S T : đ V) (u v : V)
    (h : 4 ≤ #S) (g : 4 ≤ #T) :
    ∃ a ∈ S, ∃ b ∈ T, a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ a ≠ b := by
  have j : #({u, v} : đ V) ≤ 2 := (card_insert_le u {v}).trans (by simp)
  obtain ⟨a, f, d⟩ := Ĳ (by omega : #({u, v} : đ V) < #S)
  have i : #(insert a {u, v} : đ V) ≤ 3 := (card_insert_le a _).trans (by omega)
  obtain ⟨b, e, c⟩ := Ĳ (by omega : #(insert a {u, v} : đ V) < #T)
  simp only [mem_insert, ő, not_or] at d c
  exact ⟨a, f, b, e, d.1, d.2, c.2.1, c.2.2, Ne.symm c.1⟩

lemma Ć
    (G : Ē V) [Ê G] (A B C D : đ V) (m : ℕ) (Ξ : 16 ≤ m)
    (Κ : m / 2 + 8 ≤ #A) (Λ : m / 2 + 8 ≤ #B)
    (Φ : m / 2 + 8 ≤ #C) (Χ : m / 2 + 8 ≤ #D)
    (g : ĕ A B) (f : ĕ C D) (τ : ĕ (A ∪ B) (C ∪ D))
    (K : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (W : ∀ c ∈ C, ∀ d ∈ D, G.Adj c d)
    (x y : V) (η : x ≠ y) (Ο : x ∉ (A ∪ B) ∪ (C ∪ D)) (Ρ : y ∉ (A ∪ B) ∪ (C ∪ D))
    (ζ : Õ G A B C D x) (θ : Õ G A B D C y)
    (u v : V) (ο : u ∈ A) (ρ : v ∈ A) (I : G.Adj u v) : Ė (2 * m) ⊑ G := by
  classical
  let r := (m - 4) / 2; let s := m - 4 - r
  have ξ : 1 ≤ r := by omega
  have ε : 1 ≤ s := by omega
  have ς : ∀ d ∈ D, ∀ c ∈ C, G.Adj d c := λ d h c n ↦ (W c n d h).symm
  have t (E F : đ V) (Μ : m / 2 + 8 ≤ #E) (Ν : m / 2 + 8 ≤ #F)
      (γ : ĕ E F) (Ψ : ∀ a ∈ E, ∀ b ∈ F, G.Adj a b) (a b : V) (o : a ∈ E) (e : b ∈ F) :=
    è G E F (d := 0) ε (by omega) (by omega) γ (Ô G E F Ψ) o e
      (by rw [filter_eq_self.mpr λ z Τ ↦ (Ψ z Τ b e).symm]; omega)
  have J {k l} (δ : k + l + 4 = 2 * m) := é G (A ∪ B) (C ∪ D) τ (k := k) (l := l) δ x y η Ο Ρ
  rcases ζ with ⟨υ, χ⟩ | ⟨φ, ψ⟩ <;> rcases θ with ⟨ω, X⟩ | ⟨Z, Y⟩
  · obtain ⟨a, o, b, e, H, w, Ω, β, U⟩ := ą _ _ u v υ ω
    obtain ⟨c, n, d, h, _, _, _, _, _⟩ := ą _ _ u v X χ
    obtain ⟨p, S, R, Q, P⟩ := Ă G A B ξ (by omega) (by omega) g K u v a b ο ρ (ě o).1 (ě e).1 I H w Ω β U
    obtain ⟨q, O, N, M, L⟩ := t D C Χ Φ f.symm ς c d (ě n).1 (ě h).1
    exact J (by omega) p q P (λ i ↦ by simpa [Ŋ] using L i) Q M
      (S ▸ (ě o).2) (R ▸ (ě e).2.symm) (O ▸ (ě n).2) (N ▸ (ě h).2.symm)
  · obtain ⟨a, o, b, e, H, w, _, _, _⟩ := ą _ _ u v υ Z
    obtain ⟨c, n, d, h, _, _, _, _, T⟩ := ą _ _ u v Y χ
    obtain ⟨p, S, R, Q, P⟩ := Ą G A B ξ (by omega) (by omega) g K u v a b ο ρ (ě o).1 (ě e).1 I H w
    obtain ⟨q, O, N, M, L⟩ := â G C D (d := 0) ε (by omega) (by omega) f (Ô G C D W) (ě n).1 (ě h).1 T
    exact J (by omega) p q P L Q M
      (S ▸ (ě o).2) (R ▸ (ě e).2.symm) (O ▸ (ě n).2) (N ▸ (ě h).2.symm)
  · obtain ⟨a, o, b, e, H, w, _, _, _⟩ := ą _ _ u v ω φ
    obtain ⟨c, n, d, h, _, _, _, _, T⟩ := ą _ _ u v X ψ
    obtain ⟨p, S, R, Q, P⟩ := Ą G A B ξ (by omega) (by omega) g K u v a b ο ρ (ě o).1 (ě e).1 I H w
    obtain ⟨Υ, ι, κ, μ, ν⟩ := Ý G p Q
    obtain ⟨q, O, N, M, L⟩ := â G D C (d := 0) ε (by omega) (by omega) f.symm (Ô G D C ς) (ě n).1 (ě h).1 T
    exact J (by omega) Υ q (λ i ↦ let ⟨j, hj⟩ := ν i; hj ▸ P j) (λ i ↦ by simpa [Ŋ] using L i) μ M
      ((ι.trans R) ▸ (ě e).2) ((κ.trans S) ▸ (ě o).2.symm) (O ▸ (ě n).2) (N ▸ (ě h).2.symm)
  · obtain ⟨a, o, b, e, _, _, _, _, U⟩ := ą _ _ u v φ Z
    obtain ⟨c, n, d, h, _, _, _, _, _⟩ := ą _ _ u v Y ψ
    obtain ⟨p, S, R, Q, P⟩ := ă G A B ξ (by omega) (by omega) g K u v a b ο ρ (ě o).1 (ě e).1 I U
    obtain ⟨q, O, N, M, L⟩ := t C D Φ Χ f W c d (ě n).1 (ě h).1
    exact J (by omega) p q P L Q M
      (S ▸ (ě o).2) (R ▸ (ě e).2.symm) (O ▸ (ě n).2) (N ▸ (ě h).2.symm)

lemma ć
    (c : È V) [Ë c]
    (W : É V) (m : ℕ) (K : 16 ≤ m) (e : ∀ i, m / 2 + 8 ≤ #(W i))
    (E : Í W)
    (k : Ð c W)
    (N : ∀ i, ¬ Ė (2 * m) ⊑ c i) (i : Ĕ 3) (x y : V) (l : x ≠ y)
    (H : ∀ j, x ∉ W j) (F : ∀ j, y ∉ W j) (M : Ú c W (i, 0) x) (L : Ú c W (i, 1) y) :
    ∀ j, ∀ u ∈ W j, ∀ v ∈ W j, ¬ (c i).Adj u v := by
  intro j u J v I n
  let p := Ö (i, 0)
  have g := Ø (i, 0)
  have f (a b : Ĕ 4) (P : a ≠ b) := E _ _ λ h ↦ P (g h)
  have o : ĕ (W (p 0) ∪ W (p 1)) (W (p 2) ∪ W (p 3)) :=
    ĩ ⟨Ī ⟨f 0 2 (by decide), f 0 3 (by decide)⟩,
      Ī ⟨f 1 2 (by decide), f 1 3 (by decide)⟩⟩
  have s : ∀ a ∈ W (p 0), ∀ b ∈ W (p 1), (c i).Adj a b := λ a q b z ↦
    by simpa only [p, (Ù (i, 0)).1] using k _ _ (λ h ↦ (by decide : (0 : Ĕ 4) ≠ 1) (g h)) a q b z
  have r : ∀ a ∈ W (p 2), ∀ b ∈ W (p 3), (c i).Adj a b := λ a q b z ↦
    by simpa only [p, (Ù (i, 0)).2] using k _ _ (λ h ↦ (by decide : (2 : Ĕ 4) ≠ 3) (g h)) a q b z
  have w : Õ (c i) (W (p 0)) (W (p 1)) (W (p 2)) (W (p 3)) x := M
  have t : Õ (c i) (W (p 0)) (W (p 1)) (W (p 3)) (W (p 2)) y := by fin_cases i <;> exact L
  obtain ⟨a, q⟩ := (Finite.surjective_of_injective g) j
  subst q
  apply N i
  fin_cases a
  · exact Ć (c i) _ _ _ _ m K (e _) (e _) (e _) (e _)
      (f 0 1 (by decide)) (f 2 3 (by decide)) o s r x y l (by simp [H]) (by simp [F]) w t u v J I n
  · exact Ć (c i) _ _ _ _ m K (e _) (e _) (e _) (e _)
      (f 0 1 (by decide)).symm (f 2 3 (by decide)).symm (by simpa [Ŋ] using o)
      (λ b z a q ↦ (s a q b z).symm) (λ d f c O ↦ (r c O d f).symm) x y l
      (by simp [H]) (by simp [F]) (by simpa [Õ, or_comm] using w) (by simpa [Õ, or_comm] using t) u v J I n
  · exact Ć (c i) _ _ _ _ m K (e _) (e _) (e _) (e _)
      (f 2 3 (by decide)) (f 0 1 (by decide)) o.symm r s x y l
      (by simp [H]) (by simp [F]) (by dsimp [Õ] at *; tauto) (by dsimp [Õ] at *; tauto) u v J I n
  · exact Ć (c i) _ _ _ _ m K (e _) (e _) (e _) (e _)
      (f 2 3 (by decide)).symm (f 0 1 (by decide)).symm (by simpa [Ŋ] using o.symm)
      (λ d f c O ↦ (r c O d f).symm) (λ b z a q ↦ (s a q b z).symm) x y l
      (by simp [H]) (by simp [F]) (by dsimp [Õ] at *; tauto) (by dsimp [Õ] at *; tauto) u v J I n

def Ĉ (c : È V) [Ë c]
    (W : É V) (F : đ V) (i : Ĕ 3) : đ V :=
  F.filter λ v ↦ ∃ t : Ĕ 2, Ú c W (i, t) v

lemma ĉ (c : È V) [Ë c]
    (W : É V) (F : đ V) (i : Ĕ 3) :
    Ĉ c W F i = F.filter (Ú c W (i, 0)) ∪ F.filter (Ú c W (i, 1)) := by
  ext v; simp only [Ĉ, Ő, mem_union]
  exact ⟨λ ⟨a, t, b⟩ ↦ by fin_cases t; exact Ĺ ⟨a, b⟩; exact ĺ ⟨a, b⟩,
    λ h ↦ h.elim (λ ⟨a, b⟩ ↦ ⟨a, 0, b⟩) λ ⟨a, b⟩ ↦ ⟨a, 1, b⟩⟩

lemma Ċ (c : È V) [Ë c]
    (W : É V) (F : đ V)
    (e : ∀ k, ∀ x ∈ F, ∀ y ∈ F, Ú c W k x → Ú c W k y → x = y) (i : Ĕ 3) :
    #(Ĉ c W F i) ≤ 2 := by
  have d (t : Ĕ 2) : #(F.filter (Ú c W (i, t))) ≤ 1 :=
    card_le_one.mpr λ x b y a ↦ e (i, t) x (ě b).1 y (ě a).1 (ě b).2 (ě a).2
  rw [ĉ]; have := į (F.filter (Ú c W (i, 0))) (F.filter (Ú c W (i, 1)))
  have := d 0; have := d 1; omega

lemma ċ (c : È V) [Ë c]
    (W : É V) (F : đ V)
    (g : ∀ k, ∀ x ∈ F, ∀ y ∈ F, Ú c W k x → Ú c W k y → x = y) (i : Ĕ 3) (a : #(Ĉ c W F i) = 2) :
    ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ Ú c W (i, 0) x ∧ Ú c W (i, 1) y := by
  let S := F.filter (Ú c W (i, 0)); let T := F.filter (Ú c W (i, 1))
  have f (t : Ĕ 2) : #(F.filter (Ú c W (i, t))) ≤ 1 :=
    card_le_one.mpr λ x d y b ↦ g (i, t) x (ě d).1 y (ě b).1 (ě d).2 (ě b).2
  have m : #S ≤ 1 := f 0; have l : #T ≤ 1 := f 1
  have j : #(S ∪ T) = 2 := by simpa only [ĉ] using a
  have := į S T; have := İ S T
  have e : ĕ S T := ī (card_eq_zero.mp (by omega))
  obtain ⟨x, d⟩ := ğ (by omega : 0 < #S)
  obtain ⟨y, b⟩ := ğ (by omega : 0 < #T)
  exact ⟨x, (ě d).1, y, (ě b).1, λ h ↦ ĝ e d (h ▸ b), (ě d).2, (ě b).2⟩

lemma Č (c : È V) [Ë c]
    (W : É V) (F : đ V) (m : ℕ) (q : 16 ≤ m) (b : ∀ i, m / 2 + 8 ≤ #(W i))
    (e : Í W)
    (d : Ð c W)
    (g : ∀ i, ¬ Ė (2 * m) ⊑ c i) (a : ∀ v ∈ F, ∀ j, v ∉ W j) (i : Ĕ 3) (f : #(Ĉ c W F i) = 2) :
    ∀ j, ∀ u ∈ W j, ∀ v ∈ W j, ¬ (c i).Adj u v := by
  obtain ⟨x, p, y, l, n, o, h⟩ := ċ c W F
    (λ k x p y l ↦ ë c W m (by omega) (λ j ↦ by have := b j; omega) e d g k x y (a x p) (a y l)) i f
  exact ć c W m q b e d g i x y n (a x p) (a y l) o h

lemma č (d : Ĕ 4) (L : Ç)
    (n : ∀ x a, L x a 0 ∨ L x a 1 ∨ L x a 2)
    (Q : ð L 0) (P : ñ L 1) (X : ò L 2) (W : ó L 3)
    (l : ¬ ð L 1) (m : ¬ ñ L 0) (o : ¬ ò L 3) (p : ¬ ó L 2) :
    î d L ∨ ï d L := by
  let w (t i : Ĕ 4) : Ĕ 4 := ![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]] t i
  have F : ∀ t i, w t (w t i) = i := λ t i ↦ by fin_cases t <;> fin_cases i <;> rfl
  let g (t : Ĕ 4) : ę (Ĕ 4) := ⟨w t, w t, F t, F t⟩
  have z : ∀ t a b, À (g t a) (g t b) = À a b := λ t a b ↦ by
    fin_cases t <;> fin_cases a <;> fin_cases b <;> simp [g, w, À]
  have f (t : Ĕ 4) (u : L 0 (g t 0) 0) (s : L 0 (g t 2) 0)
      (r : L 1 (g t 0) 0) (q : L 1 (g t 3) 0) :
      î d L ∨ ï d L := by
    let e := g t; let k v a c := L v (e a) c
    have ψ x : ð k x ↔ ð L x := by fin_cases t <;> simp [k, e, g, w, ð] <;> tauto
    have ω x : ñ k x ↔ ñ L x := by fin_cases t <;> simp [k, e, g, w, ñ] <;> tauto
    have I x : ò k x ↔ ò L x := by fin_cases t <;> simp [k, e, g, w, ò] <;> tauto
    have H x : ó k x ↔ ó L x := by fin_cases t <;> simp [k, e, g, w, ó] <;> tauto
    have y := ö (e.symm d) k (λ x a ↦ n x (e a)) u s r q
      ((I 2).mpr X) ((H 3).mpr W) (λ h ↦ l ((ψ 1).mp h))
      (λ h ↦ m ((ω 0).mp h)) (λ h ↦ o ((I 3).mp h)) (λ h ↦ p ((H 2).mp h))
    have O a : e a = d ↔ a = e.symm d := ⟨λ h ↦ by simpa using ķ e.symm h, λ h ↦ h ▸ e.apply_symm_apply d⟩
    have j a : í (e.symm d) a = í d (e a) := by simp only [í, O]
    rcases y with ⟨a, b, S, T, E, Y, Z, υ, φ, χ⟩ | ⟨a, b, S, E, R, U, Z, τ⟩
    · exact Ĺ ⟨e a, e b, S, T, λ h ↦ E (e.injective h), Y, Z.trans (j a), υ.trans (j b),
        by simpa only [k, e, z t a b] using φ, by simpa only [k, e, z t a b] using χ⟩
    · exact ĺ ⟨e a, e b, S, λ h ↦ E (e.injective h), by rw [z t a b]; exact R,
        λ h ↦ U ((O b).mp h), by rw [← j]; exact Z, τ⟩
  rcases Q with ⟨u, s⟩ | ⟨N, M⟩ <;> rcases P with ⟨r, q⟩ | ⟨K, J⟩
  · exact f 0 u s r q
  · exact f 2 s u J K
  · exact f 3 M N q r
  · exact f 1 N M K J

lemma Ď [ē V]
    (c : È V) [Ë c]
    (W T : É V) (F : đ V) (d : Ĕ 4) {m e : ℕ}
    (ŵ : 100 * (e + 6) + 1000 ≤ m)
    (w : Î c)
    (R : Ï c)
    (J : ∀ j, W j ⊆ T j) (K : Í T)
    (υ : ∀ v ∈ F, ∀ j, v ∉ T j) (g : ∀ j, m / 2 + 8 ≤ #(W j))
    (l : ∀ j, #(T j \ W j) ≤ e) (q : ∀ j, m ≤ #(T j) + í d j)
    (p : Ð c W)
    (o : à c W T)
    (μ : #(Ĉ c W F 0) = 2) (ω : #(Ĉ c W F 1) = 2) (Δ : ĕ (Ĉ c W F 0) (Ĉ c W F 1)) :
    ∃ i, Ė (2 * m) ⊑ c i := by
  classical
  by_contra Ν
  have Y i : ¬ Ė (2 * m) ⊑ c i := λ ς ↦ Ν ⟨i, ς⟩
  have I i j (H : i ≠ j) := (K i j H).mono (J i) (J j)
  have O v (ν : v ∈ F) j h := υ v ν j (J j h)
  have n k x Q y ε := ë c W m (by omega) (λ j ↦ by have := g j; omega) I p Y k x y (O x Q) (O y ε)
  obtain ⟨Ζ, X, Η, U, τ, γ, δ⟩ := ċ c W F n 0 μ
  obtain ⟨Ž, χ, ž, ψ, ο, Υ, Φ⟩ := ċ c W F n 1 ω
  let val : Ĕ 4 → V := ![Ζ, Η, Ž, ž]
  have Ο (i j : Ĕ 4) (ς : i.1 < 2) (Β : 2 ≤ j.1) : val i ≠ val j := λ h ↦
    have Ź : val i ∈ Ĉ c W F 0 := by fin_cases i <;> first | exact Ĝ ⟨X, 0, γ⟩ | exact Ĝ ⟨U, 1, δ⟩ | (dsimp at ς; omega)
    have ź : val j ∈ Ĉ c W F 1 := by fin_cases j <;> first | exact Ĝ ⟨χ, 0, Υ⟩ | exact Ĝ ⟨ψ, 1, Φ⟩ | (dsimp at Β; omega)
    ĝ Δ Ź (h ▸ ź)
  let f : Ĕ 4 ↪ V := ⟨val, λ i j H ↦ by
    fin_cases i <;> fin_cases j <;> first
      | rfl | exact (Ο _ _ (by decide) (by decide) H).elim | exact (Ο _ _ (by decide) (by decide) H.symm).elim
      | exact (τ H).elim | exact (τ H.symm).elim | exact (ο H).elim | exact (ο H.symm).elim⟩
  let L r a i := 4 ≤ #((W a).filter ((c i).Adj (f r)))
  have Ψ r : f r ∈ F := by fin_cases r <;> assumption
  have Z r a : f r ∉ T a := υ (f r) (Ψ r) a
  have β (S : đ (Ĕ 4)) (a b : Ĕ 4) : ĕ (S.map f) (T a ∪ T b) :=
    Ğ λ v ν Q ↦ let ⟨r, _, κ⟩ := mem_map.mp ν; (Ħ (κ ▸ Q)).elim (Z r a) (Z r b)
  have N a : í d a ≤ 2 := by unfold í; split <;> omega
  have Χ := č d L
    (λ r a ↦ by have := ø c w R (W a) (f r) (O _ (Ψ r) a); have := g a; dsimp [L]; omega)
    γ δ Υ (by dsimp [ó, L, f, val]; dsimp [Ú, Õ, Ö] at Φ; tauto)
    (λ h ↦ τ (n (0, 0) Ζ X Η U γ h))
    (λ h ↦ τ (n (0, 1) Ζ X Η U h δ))
    (λ h ↦ ο (n (1, 0) Ž χ ž ψ Υ h))
    (λ h ↦ ο (n (1, 1) Ž χ ž ψ (by dsimp [ó, L, f, val] at h; dsimp [Ú, Õ, Ö]; tauto) Φ))
  rcases Χ with ⟨Θ, Τ, ŷ, Ÿ, φ, ι, Λ, Μ, η, θ⟩ | ⟨a, b, S, E, Ω, ρ, M, ξ⟩
  · have ⟨a, b, S, T', E, ρ, hST, M, hTc, ξ, hLT⟩ :
        ∃ (a b : Ĕ 4) (S T' : đ (Ĕ 4)), a ≠ b ∧ b ≠ d ∧ ĕ S T' ∧ #S = í d a ∧ #T' = í d b ∧
          (∀ r ∈ S, L r b (À a b)) ∧ ∀ r ∈ T', L r a (À a b) := by
      by_cases Ż : Τ ≠ d
      · exact ⟨Θ, Τ, ŷ, Ÿ, φ, Ż, ι, Λ, Μ, η, θ⟩
      · exact ⟨Τ, Θ, Ÿ, ŷ, φ.symm, λ h ↦ φ (h.trans (by simpa using Ż : Τ = d).symm),
          ι.symm, Μ, Λ, by simpa only [Â Τ Θ] using θ, by simpa only [Â Τ Θ] using η⟩
    obtain ⟨z, Ι⟩ := ğ (by have := g a; omega : 0 < #(W a))
    let P : Ĕ 1 ↪ V := ⟨λ _ ↦ z, λ _ _ _ ↦ ĸ (by omega)⟩
    exact Y (À a b) (ü (t := 0) (c (À a b)) (T a) (T b) (W a) (W b) (S.map f) (T'.map f)
      (by omega) (by omega) (J a) (J b) (K a b E) (β S a b) (β T' a b)
      (Ğ λ v ν Ŷ ↦ let ⟨i, ς, hiv⟩ := mem_map.mp ν; let ⟨j, Β, hjv⟩ := mem_map.mp Ŷ;
        ĝ hST ς (f.injective (hiv.trans hjv.symm) ▸ Β))
      (l a) (l b) (by rw [ň, M]; have := N a; omega) (by rw [ň, hTc]; simp [í, ρ])
      (by rw [ň, M]; simpa using q a) (by rw [ň, hTc]; simpa using q b)
      (p a b E) (λ x Q ↦ o a x Q b E.symm)
      (λ y ε ↦ by simpa only [Â b a] using o b y ε a E)
      P (λ _ ↦ Ι) (λ i ↦ i.elim0)
      (λ x Q ↦ by obtain ⟨r, κ, rfl⟩ := mem_map.mp Q; have := ξ r κ; rw [ň, M]; have := N a; dsimp [L] at *; omega)
      (λ y ε ↦ by obtain ⟨r, κ, rfl⟩ := mem_map.mp ε; have := hLT r κ; have := û (W a) P ((c (À a b)).Adj (f r)); rw [ň, hTc, show í d b = 1 by simp [í, ρ]]; dsimp [L] at *; omega))
  · have Ξ j u (ż : u ∈ W j) v (ν : v ∈ W j) (Ε : u ≠ v) : (c 2).Adj u v := by
      obtain ⟨i, ς⟩ := w u v Ε
      fin_cases i
      · exact (Č c W F m (by omega) g I p Y O 0 μ j u ż v ν ς).elim
      · exact (Č c W F m (by omega) g I p Y O 1 ω j u ż v ν ς).elim
      · exact ς
    obtain ⟨Κ⟩ : Nonempty (Ĕ 3 ↪ W a) := Function.Embedding.nonempty_of_card_le (by simpa using (show 3 ≤ #(W a) by have := g a; omega))
    let P : Ĕ 3 ↪ V := ⟨λ i ↦ (Κ i).1, Subtype.val_injective.comp Κ.injective⟩
    refine Y 2 (ü (t := 1) (c 2) (T a) (T b) (W a) (W b) (S.map f) ∅ (by omega) (by omega)
      (J a) (J b) (K a b E) (β S a b) (by simp) (by simp) (l a) (l b)
      (by rw [ň, M]; have := N a; omega) (by simp)
      (by rw [ň, M]; have := q a; omega)
      (by have h := q b; simp only [í, if_neg ρ] at h; simp; omega)
      (by simpa only [Ω] using p a b E)
      (λ x Q ↦ by simpa only [Ω] using o a x Q b E.symm)
      (λ y ε ↦ by simpa only [Â b a, Ω] using o b y ε a E)
      P (λ i ↦ (Κ i).2) (λ i ↦ Ξ a _ (Κ _).2 _ (Κ _).2 λ Α ↦ by have := ķ Fin.val (P.injective Α); simp at this)
      (λ x Q ↦ ?_) (by simp))
    obtain ⟨r, κ, rfl⟩ := mem_map.mp Q
    have Ρ : (W b).filter (λ z ↦ ¬ (c 2).Adj (f r) z) ⊆ (W b).filter ((c 0).Adj (f r)) ∪ (W b).filter ((c 1).Adj (f r)) := λ z Ι ↦ by
      have ζ := (ě Ι).1
      obtain ⟨k, Γ⟩ := w (f r) z λ Α ↦ O _ (Ψ r) b (Α.symm ▸ ζ)
      fin_cases k
      · exact ĭ _ (Ĝ ⟨ζ, Γ⟩)
      · exact Į _ (Ĝ ⟨ζ, Γ⟩)
      · exact ((ě Ι).2 Γ).elim
    have Ŵ := (Ġ Ρ).trans (į ..)
    have Ź : #((W b).filter ((c 0).Adj (f r))) ≤ 3 := by have := (ξ r κ).1; dsimp [L] at this; omega
    have ź : #((W b).filter ((c 1).Adj (f r))) ≤ 3 := by have := (ξ r κ).2; dsimp [L] at this; omega
    have := ģ (s := W b) ((c 2).Adj (f r))
    have := g b; have := N a; rw [ň, M]; omega

lemma ď [ē V]
    (c : È V) [Ë c]
    (W T : É V) (F : đ V) {m e : ℕ} (ź : 100 * (e + 6) + 1000 ≤ m)
    (J : Î c)
    (M : Ï c)
    (K : ∀ j, W j ⊆ T j) (H : Í T)
    (E : ∀ v ∈ F, ∀ j, v ∉ T j) (η : ∀ v ∈ F, ∃ k, Ú c W k v) (Ŷ : #F ≤ 6)
    (o : ∀ j, m / 2 + 8 ≤ #(W j)) (n : ∀ j, #(T j \ W j) ≤ e)
    (Z : (∑ j, #(T j)) + #F = 4 * m) (g : ∀ j, #(T j) < m)
    (r : Ð c W)
    (s : à c W T) :
    ∃ i, Ė (2 * m) ⊑ c i := by
  classical
  by_contra ψ
  have τ i : ¬ Ė (2 * m) ⊑ c i := λ Y ↦ ψ ⟨i, Y⟩
  have R i j (ς : i ≠ j) := (H i j ς).mono (K i) (K j)
  have ο v (L : v ∈ F) j h := E v L j (K j h)
  have N k x ι y κ := ë c W m (by omega) (λ j ↦ by have := o j; omega) R r τ k x y (ο x ι) (ο y κ)
  let S := Ĉ c W F
  have U : F = S 0 ∪ S 1 ∪ S 2 := by
    ext v; constructor
    · intro L; obtain ⟨⟨i, t⟩, hit⟩ := η v L; have Φ : v ∈ S i := Ĝ ⟨L, t, hit⟩
      fin_cases i; exact ĭ _ (ĭ _ Φ); exact ĭ _ (Į _ Φ); exact Į _ Φ
    · intro L; exact (Ħ L).elim (λ h ↦ (Ħ h).elim (λ h ↦ (ě h).1) (λ h ↦ (ě h).1)) λ h ↦ (ě h).1
  have I i := Ċ c W F N i
  have Ο : #F ≤ #(S 0) + #(S 1) + #(S 2) := by
    rw [U]; exact (į ..).trans (Nat.add_le_add_right (į ..) _)
  have ω : ¬ ∀ i, #(S i) = 2 := λ Ÿ ↦ by
    obtain ⟨u, X, v, L, Χ⟩ := one_lt_card.mp (by have := o 0; omega : 1 < #(W 0))
    obtain ⟨i, Y⟩ := J u v Χ
    exact Č c W F m (by omega) o R r τ ο i (Ÿ i) 0 u X v L Y
  have Κ : #(T 0) + #(T 1) + #(T 2) + #(T 3) + #F = 4 * m := by simpa only [ń, add_assoc] using Z
  have ž := g 0; have Α := g 1; have Β := g 2; have Γ := g 3
  have Ż : #(S 0) ≤ 2 := I 0; have ż : #(S 1) ≤ 2 := I 1; have Ž : #(S 2) ≤ 2 := I 2
  by_cases Ų : #F = 6
  · exact ω λ i ↦ by fin_cases i <;> dsimp <;> omega
  by_cases ű : #F = 4
  · have ⟨i, Y⟩ : ∃ i, #(S i) = 2 := by
      by_cases Θ : #(S 0) = 2; exact ⟨0, Θ⟩
      by_cases Μ : #(S 1) = 2; exact ⟨1, Μ⟩
      exact ⟨2, by omega⟩
    obtain ⟨x, ι, y, κ, φ, Ψ, Ω⟩ := ċ c W F N i Y
    have υ : ∃ a b : Ĕ 4, a ≠ b ∧ À a b = i ∧
        4 ≤ #((W b).filter ((c i).Adj x)) ∧ 4 ≤ #((W a).filter ((c i).Adj y)) := by
      let p := Ö (i, 0)
      have μ : Õ (c i) (W (p 0)) (W (p 1)) (W (p 3)) (W (p 2)) y := by fin_cases i <;> exact Ω
      have Q : p 0 ≠ p 1 := λ h ↦ (by decide : (0 : Ĕ 4) ≠ 1) (Ø (i, 0) h)
      have O : p 2 ≠ p 3 := λ h ↦ (by decide : (2 : Ĕ 4) ≠ 3) (Ø (i, 0) h)
      have ⟨hc01, hc23⟩ := Ù (i, 0)
      rcases Ψ with ⟨Ν, Ξ⟩ | ⟨Ν, Ξ⟩ <;> rcases μ with ⟨β, γ⟩ | ⟨β, γ⟩
      · exact ⟨p 3, p 2, O.symm, (Â ..).trans hc23, Ξ, γ⟩
      · exact ⟨p 1, p 0, Q.symm, (Â ..).trans hc01, Ν, β⟩
      · exact ⟨p 0, p 1, Q, hc01, Ν, β⟩
      · exact ⟨p 2, p 3, O, hc23, Ξ, γ⟩
    obtain ⟨a, b, f, q, Δ, Ε⟩ := υ
    obtain ⟨z, Ζ⟩ := ğ (by have := o a; omega : 0 < #(W a))
    let P : Ĕ 1 ↪ V := ⟨λ _ ↦ z, λ _ _ _ ↦ ĸ (by omega)⟩
    exact τ i (ü (t := 0) (c i) (T a) (T b) (W a) (W b) {x} {y} (by omega) (by omega)
      (K a) (K b) (H a b f) (by simp [E x ι]) (by simp [E y κ]) (by simp [φ])
      (n a) (n b) (by simp) (by simp) (by fin_cases a <;> dsimp <;> simp <;> omega) (by fin_cases b <;> dsimp <;> simp <;> omega)
      (by simpa only [q] using r a b f) (λ u X ↦ by simpa only [q] using s a u X b f.symm)
      (λ u X ↦ by simpa only [Â b a, q] using s b u X a f)
      P (λ _ ↦ Ζ) (λ j ↦ j.elim0)
      (λ u X ↦ by rcases mem_singleton.mp X with rfl; simp only [card_singleton]; omega)
      (λ u X ↦ by rcases mem_singleton.mp X with rfl; have := û (W a) P ((c i).Adj u); simp only [card_singleton]; omega))
  · have Ι : #F = 5 := by omega
    have ⟨d, hsz⟩ : ∃ d : Ĕ 4, ∀ j, m ≤ #(T j) + í d j := by
      have ν (d : Ĕ 4) (h : #(T d) + 2 = m) : ∃ d : Ĕ 4, ∀ j, m ≤ #(T j) + í d j :=
        ⟨d, λ j ↦ by fin_cases d <;> fin_cases j <;> dsimp [í] at h ⊢ <;> omega⟩
      rcases (by omega : #(T 0) + 2 = m ∨ #(T 1) + 2 = m ∨ #(T 2) + 2 = m ∨ #(T 3) + 2 = m) with h | h | h | h
      · exact ν 0 h
      · exact ν 1 h
      · exact ν 2 h
      · exact ν 3 h
    have Υ : ¬ (#(S 0) = 2 ∧ #(S 1) = 2 ∧ #(S 2) = 2) := λ ⟨Θ, Μ, ų⟩ ↦ ω λ i ↦ by fin_cases i <;> assumption
    have Λ : #(S 0) + #(S 1) + #(S 2) = 5 := by omega
    have ξ : ĕ (S 0) (S 1) := ī (card_eq_zero.mp (by have := İ (S 0) (S 1); have ŵ := į (S 0 ∪ S 1) (S 2); rw [← U, Ι] at ŵ; omega))
    have ζ : ĕ (S 0 ∪ S 1) (S 2) := ī (card_eq_zero.mp (by have := İ (S 0 ∪ S 1) (S 2); rw [← U, Ι, card_union_of_disjoint ξ] at this; omega))
    have ρ : Pairwise λ i j ↦ ĕ (S i) (S j) := λ i j ς ↦ by
      have ⟨h02, h12⟩ := disjoint_union_left.mp ζ
      fin_cases i <;> fin_cases j <;> first | exact (ς rfl).elim | exact ξ | exact ξ.symm | exact h02 | exact h02.symm | exact h12 | exact h12.symm
    have ⟨σ, hσ0, hσ1⟩ : ∃ σ : ę (Ĕ 3), #(S (σ 0)) = 2 ∧ #(S (σ 1)) = 2 := by
      by_cases ų : #(S 2) = 1; · exact ⟨Equiv.refl _, by simpa using (show #(S 0) = 2 by omega), by simpa using (show #(S 1) = 2 by omega)⟩
      by_cases Μ : #(S 1) = 1; · exact ⟨Equiv.swap 1 2, by rw [show (Equiv.swap (1 : Ĕ 3) 2) 0 = 0 by decide]; omega, by simpa using (show #(S 2) = 2 by omega)⟩
      exact ⟨Equiv.swap 0 2, by simpa using (show #(S 2) = 2 by omega), by rw [show (Equiv.swap (0 : Ĕ 3) 2) 1 = 1 by decide]; omega⟩
    obtain ⟨π, hπ⟩ := (by decide : ∀ σ : ę (Ĕ 3), ∃ π : ę (Ĕ 4), ∀ a b : Ĕ 4, a ≠ b → À (π a) (π b) = σ (À a b)) σ
    let ε i := c (σ i); let δ a := W (π a); let Η a := T (π a)
    have l i : Ĉ ε δ F i = S (σ i) := by
      ext v; simp only [S, Ĉ, Ő]
      refine and_congr_right λ _ ↦ ?_
      rw [Þ, Þ]; constructor
      · rintro ⟨a, b, f, q, Ρ, Τ⟩; exact ⟨π a, π b, π.injective.ne f, by rw [hπ a b f]; exact σ.injective.ne q, Ρ, Τ⟩
      · rintro ⟨a, b, f, q, Ρ, Τ⟩
        have χ := π.symm.injective.ne f
        exact ⟨π.symm a, π.symm b, χ, λ ŷ ↦ q (by have h := hπ _ _ χ; simp only [π.apply_symm_apply, ŷ] at h; exact h),
          by simpa only [ε, δ, π.apply_symm_apply] using Ρ, by simpa only [ε, δ, π.apply_symm_apply] using Τ⟩
    obtain ⟨i, Y⟩ := Ď ε δ Η F (π.symm d) ź
      (λ x y φ ↦ let ⟨k, ν⟩ := J x y φ; ⟨σ.symm k, by simpa [ε] using ν⟩)
      (λ i j x y Y Ź ↦ σ.injective (M (σ i) (σ j) x y Y Ź))
      (λ a ↦ K (π a)) (λ a b f ↦ H (π a) (π b) (π.injective.ne f))
      (λ v L a ↦ E v L (π a)) (λ a ↦ o (π a)) (λ a ↦ n (π a))
      (λ a ↦ by have h := hsz (π a); have Ŵ : π a = d ↔ a = π.symm d := ⟨λ h ↦ by simpa using ķ π.symm h, λ h ↦ h ▸ π.apply_symm_apply d⟩; simpa only [Η, í, Ŵ] using h)
      (λ a b f x ι y κ ↦ by change (c (σ (À a b))).Adj x y; rw [← hπ a b f]; exact r _ _ (π.injective.ne f) x ι y κ)
      (λ a v L b θ ↦ by change #((W (π b)).filter λ w ↦ ¬ (c (σ (À a b))).Adj v w) ≤ 12; rw [← hπ a b θ.symm]; exact s (π a) v L (π b) (π.injective.ne θ))
      (by rw [l]; exact hσ0) (by rw [l]; exact hσ1)
      (by rw [l, l]; exact ρ (σ.injective.ne (by decide : (0 : Ĕ 3) ≠ 1)))
    exact ψ ⟨σ i, Y⟩

lemma Đ [ē V]
    (c : È V) [Ë c]
    (W : É V) (m : ℕ) (ξ : 1000000000 ≤ m) (τ : Fintype.card V = 4 * m)
    (S : Í W) (Q : ∑ i, #(W i) = 4 * m)
    (α : ℝ) (hα : α ≤ ã) (w : ∀ i, (1 - α) * (m : ℝ) ≤ #(W i))
    (E : ∀ i j, i ≠ j → (1 - α) * (#(W i) : ℝ) * #(W j) ≤ ∑ x ∈ W i, (#((W j).filter ((c (À i j)).Adj x)) : ℝ))
    (f : Î c)
    (l : Ï c) :
    ∃ i, Ė (2 * m) ⊑ c i := by
  classical
  by_contra q
  have N i : ¬ Ė (2 * m) ⊑ c i := λ ν ↦ q ⟨i, ν⟩
  obtain ⟨K, _, u, s, g, O, n⟩ := ç c W m ξ τ S Q α hα w E f N
  let e := å m
  let F := univ.filter λ v ↦ (∀ i, v ∉ K i) ∧ ∃ k, Ú c K k v
  have R : 100 * (e + 6) + 1000 ≤ m := by dsimp [e, å, ä]; omega
  have U : #F ≤ 6 := ì c K m (by omega) (λ i ↦ by have := g i; omega) u n N
  obtain ⟨T, I, o, M, d, Y⟩ := ù c f l K (λ i ↦ by have := g i; omega) u
  have X i : ĕ F (T i) := Ğ λ v ψ ω ↦
    (Ĥ (M ▸ Ĭ ⟨i, ġ _, ω⟩)).2 ψ
  have P : (∑ i, #(T i \ K i)) ≤ #(univ \ univ.biUnion K) := by
    simpa [show univ.filter (λ v ↦ ∀ i, v ∉ K i) = univ \ univ.biUnion K by ext v; simp] using Y
  have p i : #(T i \ K i) ≤ e :=
    (single_le_sum (λ j _ ↦ Nat.zero_le (#(T j \ K j))) (ġ i)).trans (P.trans O)
  have r : (∑ i, #(T i)) + #F = 4 * m := by
    have υ := Ķ (subset_univ F)
    rw [← M, card_biUnion λ i _ j _ φ ↦ o i j φ, ŋ, τ] at υ; exact υ
  by_cases J : ∃ a b, a ≠ b ∧ m ≤ #(T a) ∧ m ≤ #(T b)
  · obtain ⟨a, b, H, Z, μ⟩ := J
    obtain ⟨z, ς⟩ := ğ (by have := g a; omega : 0 < #(K a))
    exact N (À a b) (ü (t := 0) (c (À a b)) (T a) (T b) (K a) (K b) ∅ ∅ (by omega) (by omega)
      (I a) (I b) (o a b H) (by simp) (by simp) (by simp) (p a) (p b) (by simp) (by simp)
      (by simpa using Z) (by simpa using μ) (n a b H) (λ x ο ↦ d a x ο b H.symm)
      (λ y ρ ↦ by simpa only [Â b a] using d b y ρ a H)
      ⟨λ _ ↦ z, λ _ _ _ ↦ ĸ (by omega)⟩ (λ _ ↦ ς) (λ i ↦ i.elim0) (by simp) (by simp))
  · by_cases L : ∃ a, m ≤ #(T a)
    · obtain ⟨a, Z⟩ := L
      exact q (ÿ c K T F R f l I o X U r s p n d a Z
        λ i ↦ by by_contra! h; exact J ⟨a, Á i a, (Ã i a).symm, Z, h⟩)
    · exact q (ď c K T F R f l I o (λ v χ j ↦ ĝ (X j) χ)
        (λ v χ ↦ (ě χ).2.2) U g p r (λ a ↦ by by_contra! h; exact L ⟨a, h⟩) n d)end Z

open Filter Z in
theorem OMA_E556_4X.sol :
  ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∀ᶠ n : ℕ in atTop, Even n →
      ∀ c : Fin 3 → SimpleGraph (Fin (2 * n)), (⊤ : SimpleGraph (Fin (2 * n))).IsEdgeColouring c →
        ∀ f : Fin (2 * n) → Fin 4,
          (∀ j, (1 - α) * n / 2 ≤ (Nat.card {v // f v = j} : ℝ)) →
          (∀ k S T, (k, S, T) ∈ ([(0, {0}, {1}), (0, {2}, {3}), (1, {0}, {3}), (1, {1}, {2}), (2, {0}, {2}), (2, {1}, {3})] : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4))) →
            (1 - α) * Nat.card {v // f v ∈ S} * Nat.card {v // f v ∈ T} ≤
              (Nat.card {e : Fin (2 * n) × Fin (2 * n) // f e.1 ∈ S ∧ f e.2 ∈ T ∧ (c k).Adj e.1 e.2} : ℝ)) →
          ∃ i, cycleGraph n ⊑ c i := by
  classical
  refine ⟨ã, æ, λ α _ hα ↦ ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 * 1000000000)] with n K
  rintro ⟨m, rfl⟩
  rw [show m + m = 2 * m by omega, show 2 * (2 * m) = 4 * m by omega]
  intro c I f g l
  let σ : ę (Ĕ 3) := Equiv.swap 1 2
  let d i := c (σ i)
  let W (j : Ĕ 4) : đ (Ĕ (4 * m)) := univ.filter (f · = j)
  have p : ∀ i j : Ĕ 4, i < j → (σ (À i j), {i}, {j}) ∈
      ([(0, {0}, {1}), (0, {2}, {3}), (1, {0}, {3}), (1, {1}, {2}), (2, {0}, {2}), (2, {1}, {3})] :
        List (Ĕ 3 × đ (Ĕ 4) × đ (Ĕ 4))) := by decide
  have s (i j : Ĕ 4) (b : i < j) : (1 - α) * (#(W i) : ℝ) * #(W j) ≤
      ∑ x ∈ W i, (#((W j).filter ((d (À i j)).Adj x)) : ℝ) := by
    have h := l _ _ _ (p i j b)
    have t (a : Ĕ 4) : Nat.card {v : Ĕ (4 * m) // f v ∈ ({a} : đ (Ĕ 4))} = #(W a) := by
      simp [W, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have F : Nat.card {e : Ĕ (4 * m) × Ĕ (4 * m) // f e.1 ∈ ({i} : đ (Ĕ 4)) ∧ f e.2 ∈ ({j} : đ (Ĕ 4)) ∧ (d (À i j)).Adj e.1 e.2} =
        ∑ x ∈ W i, #((W j).filter ((d (À i j)).Adj x)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
      trans ∑ x, if f x = i then #((W j).filter ((d (À i j)).Adj x)) else 0
      · exact sum_congr rfl λ x _ ↦ by
          by_cases H : f x = i
          · simp only [W, ő, H, ŏ, ↓reduceIte, ite_and, card_filter, ← sum_filter]
          · simp [H]
      · simp only [W, ← sum_filter]
    rw [t, t, F] at h; exact_mod_cast h
  obtain ⟨i, r⟩ := Đ d W m (by omega) (by simp)
    (λ i j b ↦ Ğ λ v r z ↦ b ((ě r).2.symm.trans (ě z).2))
    (by simpa [W] using sum_card_fiberwise_eq_card_filter (univ : đ (Ĕ (4 * m))) (univ : đ (Ĕ 4)) f)
    α hα
    (λ i ↦ by
      have h := g i
      have t : Nat.card {v : Ĕ (4 * m) // f v = i} = #(W i) := by simp [W, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have F : (1 - α) * ((2 * m : ℕ) : ℝ) / 2 = (1 - α) * m := by push_cast; ring
      rwa [t, F] at h)
    (λ i j b ↦ by
      by_cases q : i < j; · exact s i j q
      have E : j < i := lt_of_le_of_ne (le_of_not_gt q) b.symm
      have o : (∑ x ∈ W j, #((W i).filter ((d (À i j)).Adj x))) =
          ∑ x ∈ W i, #((W j).filter ((d (À i j)).Adj x)) := by
        simp only [card_filter]; rw [sum_comm]; exact sum_congr rfl λ _ _ ↦ sum_congr rfl λ _ _ ↦ by simp [(d _).adj_comm]
      calc _ = (1 - α) * (#(W j) : ℝ) * #(W i) := by ring
        _ ≤ _ := by simpa only [Â j i] using s j i E
        _ = _ := by exact_mod_cast o)
    (λ x y u ↦ by
      have h : (⊤ : Ē (Ĕ (4 * m))).Adj x y := u
      rw [I.1, SimpleGraph.iSup_adj] at h
      obtain ⟨k, J⟩ := h; exact ⟨σ.symm k, by simpa [d] using J⟩)
    (λ i j x y r z ↦ σ.injective (by by_contra w; exact SimpleGraph.disjoint_left.mp (I.2 (σ i) (σ j) w) x y r z))
  exact ⟨σ i, r⟩

theorem OMA.solution : OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R1.H1 :=
  OMA_E556_4X.sol
