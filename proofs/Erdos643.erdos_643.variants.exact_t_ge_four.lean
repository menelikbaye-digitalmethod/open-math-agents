import FormalConjectures.ErdosProblems.«643»
import Mathlib
/-! -/
noncomputable section
open scoped Classical
open Finset
namespace Z
abbrev À := Finset
abbrev Á := Sym2
abbrev Â := Fintype
abbrev Ã := DecidableEq
abbrev Ä := Equiv.Perm
abbrev Å := @Or.inl
abbrev Æ := @Or.inr
abbrev Ç := Fin
abbrev È := @Disjoint
abbrev É := @Insert.insert
abbrev Ê {α : Type*} [Â α] : À α := univ
abbrev Ë {α : Type*} (s : À α) := s.Nonempty
abbrev Î {α : Type*} (s : À α) := s.offDiag
abbrev Ï {α : Type*} (e : Á α) := e.IsDiag
abbrev Ð (n : ℕ) := À (À (Fin n))
abbrev Ñ (n : ℕ) := À (Fin n)
abbrev Ò (m : ℕ) := À (Á (Fin m))
abbrev Ó (X : Type*) (m : ℕ) := À (X × Á (Fin m))
abbrev Ô (V : Type*) := À (À V)
abbrev Õ {α : Type*} [Ã α] (F : Ô α) := F.HasRepeatedDisjointUnion
abbrev Ö {α : Type*} (F : Ô α) (t : ℕ) := F.IsUniform t
lemma Ø : type_of% @mem_filter := @mem_filter
lemma Ù : type_of% @Nat.mul_le_mul_right := @Nat.mul_le_mul_right
lemma Ú : type_of% @card_le_card := @card_le_card
lemma Û : type_of% @Nat.mul_le_mul_left := @Nat.mul_le_mul_left
lemma Ü : type_of% @mem_powersetCard := @mem_powersetCard
lemma Ý : type_of% @mem_univ := @mem_univ
lemma Þ : type_of% @mul_le_mul_of_nonneg_left := @mul_le_mul_of_nonneg_left
lemma à : type_of% @mem_image := @mem_image
lemma á : type_of% @disjoint_left := @disjoint_left
lemma â : type_of% @sum_le_sum := @sum_le_sum
lemma ã : type_of% @mem_inter := @mem_inter
lemma ä : type_of% @true_and := @true_and
lemma å : type_of% @card_le_card_of_injOn := @card_le_card_of_injOn
lemma æ : type_of% @mem_sdiff := @mem_sdiff
lemma ç : type_of% @eq_of_subset_of_card_le := @eq_of_subset_of_card_le
lemma è : type_of% @Fintype.card_fin := @Fintype.card_fin
lemma é : type_of% @card_biUnion_le := @card_biUnion_le
lemma ê : type_of% @mem_singleton := @mem_singleton
lemma ë : type_of% @mem_biUnion := @mem_biUnion
lemma ì : type_of% @card_erase_of_mem := @card_erase_of_mem
lemma í : type_of% @mem_product := @mem_product
lemma î : type_of% @card_pos := @card_pos
lemma ï : type_of% @smul_eq_mul := @smul_eq_mul
lemma ð : type_of% @sdiff_subset := @sdiff_subset
lemma ñ : type_of% @mem_insert := @mem_insert
lemma ò : type_of% @subset_univ := @subset_univ
lemma ó : type_of% @mul_le_mul_of_nonneg_right := @mul_le_mul_of_nonneg_right
lemma ô : type_of% @mem_of_mem_erase := @mem_of_mem_erase
lemma õ : type_of% @sum_const := @sum_const
lemma ö : type_of% @sum_congr := @sum_congr
lemma ø : type_of% @card_union_of_disjoint := @card_union_of_disjoint
lemma ù : type_of% @card_sdiff_of_subset := @card_sdiff_of_subset
lemma ú : type_of% @card_univ := @card_univ
lemma û : type_of% @Nat.pow_le_pow_left := @Nat.pow_le_pow_left
lemma ü : type_of% @card_filter_add_card_filter_not := @card_filter_add_card_filter_not
lemma ý : type_of% @Sym2.eq_iff := @Sym2.eq_iff
lemma þ : type_of% @insert_erase := @insert_erase
lemma ÿ : type_of% @mem_erase := @mem_erase
lemma Ā : type_of% @card_union_le := @card_union_le
lemma ā : type_of% @card_filter := @card_filter
lemma Ă : type_of% @mem_offDiag := @mem_offDiag
lemma ă : type_of% @le_div_iff₀ := @le_div_iff₀
lemma Ą : type_of% @mem_union_left := @mem_union_left
lemma ą : type_of% @mem_union_right := @mem_union_right
lemma Ć : type_of% @mem_union := @mem_union
lemma ć : type_of% @mem_insert_self := @mem_insert_self
lemma Ĉ : type_of% @card_image_of_injective := @card_image_of_injective
lemma ĉ : type_of% @card_eq_sum_ones := @card_eq_sum_ones
lemma Ċ : type_of% @not_nonempty_iff_eq_empty := @not_nonempty_iff_eq_empty
lemma ċ : type_of% @card_image_le := @card_image_le
lemma Č : type_of% @mul_comm := @mul_comm
lemma č : type_of% @disjoint_union_right := @disjoint_union_right
lemma Ď : type_of% @card_powersetCard := @card_powersetCard
lemma ď : type_of% @sum_add_distrib := @sum_add_distrib
lemma Đ : type_of% @card_product := @card_product
lemma đ : type_of% @sdiff_union_of_subset := @sdiff_union_of_subset
lemma Ē : type_of% @card_union_add_card_inter := @card_union_add_card_inter
lemma ē : type_of% @inter_subset_right := @inter_subset_right
lemma Ĕ : type_of% @Nat.pow_le_pow_right := @Nat.pow_le_pow_right
lemma ĕ : type_of% @mem_sigma := @mem_sigma
lemma Ė : type_of% @Set.mem_ofPred_eq := @Set.mem_ofPred_eq
lemma ė : type_of% @Nat.choose_le_pow := @Nat.choose_le_pow
lemma Ę : type_of% @Sym2.eq_swap := @Sym2.eq_swap
lemma ę : type_of% @mem_coe := @mem_coe
lemma Ě : type_of% @filter_subset := @filter_subset
lemma ě : type_of% @disjoint_iff_inter_eq_empty := @disjoint_iff_inter_eq_empty
lemma Ĝ : type_of% @Nat.mul_le_mul := @Nat.mul_le_mul
lemma ĝ : type_of% @mul_sum := @mul_sum
lemma Ğ : type_of% @inter_subset_inter := @inter_subset_inter
lemma ğ : type_of% @Nat.le_of_mul_le_mul_right := @Nat.le_of_mul_le_mul_right
lemma Ġ : type_of% @min_le_right := @min_le_right
lemma ġ : type_of% @Nat.sub_le := @Nat.sub_le
lemma Ģ : type_of% @Nat.cast_sub := @Nat.cast_sub
lemma ģ : type_of% @card_insert_of_notMem := @card_insert_of_notMem
lemma Ĥ : type_of% @Nat.descFactorial_eq_factorial_mul_choose := @Nat.descFactorial_eq_factorial_mul_choose
lemma ĥ : type_of% @card_eq_sum_card_fiberwise := @card_eq_sum_card_fiberwise
lemma Ħ : type_of% @Sym2.congr_right := @Sym2.congr_right
lemma ħ : type_of% @mul_assoc := @mul_assoc
lemma Ĩ : type_of% @card_image_of_injOn := @card_image_of_injOn
lemma ĩ : type_of% @Nat.div_mul_le_self := @Nat.div_mul_le_self
lemma Ī : type_of% @sum_comm := @sum_comm
lemma ī : type_of% @le_trans := @le_trans
lemma Ĭ : type_of% @insert_comm := @insert_comm
lemma ĭ : type_of% @div_le_iff₀ := @div_le_iff₀
lemma Į : type_of% @congrArg := @congrArg
lemma į : type_of% @coe_filter := @coe_filter
lemma İ : type_of% @card_sigma := @card_sigma
lemma ı : type_of% @mul_pow := @mul_pow
lemma Ĳ : type_of% @one_mul := @one_mul
lemma ĳ : type_of% @Nat.add_le_add_left := @Nat.add_le_add_left
lemma Ĵ : type_of% @card_singleton := @card_singleton
lemma ĵ : type_of% @Finset.disjoint_union_right := @Finset.disjoint_union_right
lemma Ķ : type_of% @one_lt_card := @one_lt_card
lemma ķ : type_of% @min_le_left := @min_le_left
lemma ĸ : type_of% @inter_subset_left := @inter_subset_left
lemma Ĺ : type_of% @pow_le_pow_left₀ := @pow_le_pow_left₀
lemma ĺ : type_of% @notMem_erase := @notMem_erase
lemma Ļ : type_of% @card_eq_zero := @card_eq_zero
lemma ļ : type_of% @card_biUnion := @card_biUnion
lemma Ľ : type_of% @ne_of_mem_erase := @ne_of_mem_erase
lemma ľ : type_of% @Nat.le_div_iff_mul_le := @Nat.le_div_iff_mul_le
lemma Ŀ : type_of% @lt_or_gt_of_ne := @lt_or_gt_of_ne
lemma ŀ : type_of% @singleton_subset_iff := @singleton_subset_iff
lemma Ł : type_of% @Nat.add_le_add_right := @Nat.add_le_add_right
lemma ł : type_of% @pow_pos := @pow_pos
lemma Ń : type_of% @mul_pos := @mul_pos
lemma ń : type_of% @mul_nonneg := @mul_nonneg
lemma Ņ : type_of% @inter_comm := @inter_comm
lemma ņ : type_of% @disjoint_union_left := @disjoint_union_left
lemma Ň : type_of% @card_sdiff := @card_sdiff
lemma ň : type_of% @Nat.sub_add_cancel := @Nat.sub_add_cancel
lemma ŉ : type_of% @union_subset := @union_subset
lemma Ŋ : type_of% @mem_insert_of_mem := @mem_insert_of_mem
lemma ŋ : type_of% @sum_mul := @sum_mul
lemma Ō : type_of% @mem_image_of_mem := @mem_image_of_mem
lemma ō : type_of% @Fintype.card_coe := @Fintype.card_coe
lemma Ŏ : type_of% @add_le_add := @add_le_add

section

section

open Filter

lemma 𝒬 {α : Type*} [Ã α]
    {S M : À (À α)} {v : α} {t : ℕ} (P : 0 < t)
    (Q : ∀ E ∈ S, v ∈ E) (U : ∀ E ∈ M, v ∉ E)
    (c : ∀ {E F}, E ∈ M → F ∈ M → E ≠ F → Disjoint E F)
    (l : (S ∪ M).IsUniform t) : ¬ (S ∪ M).HasRepeatedDisjointUnion := by
  rintro ⟨A, q, B, O, C, N, D, L, p, H, k, _, _, J, I, T, R⟩
  have a {E : À α} (K : E ∈ S ∪ M) (hnv : v ∉ E) : E ∈ M :=
    (Ć.1 K).resolve_left fun h ↦ hnv (Q E h)
  have b {X Y : À α} (hX : X ∈ S ∪ M) (hY : Y ∈ S ∪ M)
      (hXY : È X Y) : ∃ E ∈ M, E = X ∨ E = Y := by
    by_cases w : v ∈ X
    · exact ⟨Y, a hY (á.1 hXY w), Æ rfl⟩
    · grind
  by_cases y : v ∈ A ∪ B
  · have ⟨E, n, K⟩ := b q O p
    have ⟨F, m, V⟩ := b N L H
    have z : E ≠ F := by grind
    have f : E ⊆ A ∪ B := by grind
    have e : F ⊆ A ∪ B := by grind
    have g : v ∉ E ∪ F := by grind
    have G := Ú (insert_subset y (ŉ f e))
    rw [ģ g, ø (c n m z),
      l _ (ą S n), l _ (ą S m),
      ø p, l _ q, l _ O] at G
    omega
  · have i : v ∉ C ∪ D := k ▸ y
    have o := a q fun j ↦ y (Ą B j)
    have ⟨x, d⟩ := î.1 ((l _ q).symm ▸ P)
    rcases Ć.1 (k ▸ Ą B d) with u | r
    · exact á.1 (c o (a N fun j ↦ i (Ą D j)) J) d u
    · exact á.1 (c o (a L fun j ↦ i (ą C j)) I) d r
lemma 𝓙 (n t : ℕ) (B : 0 < n) (r : 0 < t) :
    (n - 1).choose (t - 1) + (n - 1) / t ≤
      Hypergraph.extremalNumber n t (fun H ↦ ¬ H.HasRepeatedDisjointUnion) := by
  let v : Ç n := ⟨0, B⟩
  let m := (n - 1) / t
  have G : m * t ≤ n - 1 := ĩ _ _
  have F (i : Ç m) (j : Ç t) : 1 + i.1 * t + j.1 < n := by have := Ù t (Nat.succ_le_of_lt i.2); have := j.2; rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at *; omega
  let 𝒟 (i : Ç m) : Ñ n := univ.image fun j : Ç t ↦ ⟨1 + i.1 * t + j.1, F i j⟩
  have w (i : Ç m) : #(𝒟 i) = t := by
    rw [Ĉ _ fun j k h ↦ Fin.ext (by simp at h; omega)]; simp
  have A (i : Ç m) : v ∉ 𝒟 i := by simp [𝒟, v, Fin.ext_iff]
  have u (i j : Ç m) (h : i ≠ j) : Disjoint (𝒟 i) (𝒟 j) := by
    rw [á]; intro x c p
    simp only [𝒟, à, Ý, ä, Fin.ext_iff] at c p
    have ⟨a, I⟩ := c; have ⟨b, D⟩ := p
    have f : i.1 ≠ j.1 := fun e ↦ h (Fin.ext e)
    rcases Ŀ f with l | l <;> nlinarith [a.2, b.2]
  have C : Function.Injective 𝒟 := fun i j e ↦ by
    by_contra! h; have ⟨x, c⟩ := î.1 (show 0 < #(𝒟 j) by rw [w]; exact r)
    exact á.1 (e ▸ u i j h) c c
  let S := {E ∈ (univ : Ñ n).powersetCard t | {v} ⊆ E}
  let M := (univ : Ñ m).image 𝒟
  have y : ∀ E ∈ S, v ∈ E := fun E h ↦ (Ø.1 h).2 (by simp)
  have z : ∀ E ∈ M, v ∉ E := by intro E h; obtain ⟨i, _, rfl⟩ := à.1 h; exact A i
  have q : (S ∪ M).IsUniform t := fun E h ↦ by
    rcases Ć.1 h with h | h
    · exact (Ü.1 (Ø.1 h).1).2
    · obtain ⟨i, _, rfl⟩ := à.1 h; exact w i
  have d : #(S ∪ M) = (n - 1).choose (t - 1) + m := by
    rw [ø (á.2 fun E f o ↦ z E o (y E f)),
      Ĉ _ C, ú, è]
    simpa [S] using card_filter_powersetCard_subset ({v} : Ñ n) univ t (by simp) (by simpa)
  by_contra! h
  exact 𝒬 r y z (fun f o g ↦ by
    obtain ⟨i, _, rfl⟩ := à.1 f; obtain ⟨j, _, rfl⟩ := à.1 o
    exact u i j fun e ↦ g (e ▸ rfl)) q
    ((Erdos643.forcingThreshold_le_iff n t _).1 (by rw [d, Erdos643.forcingThreshold]; omega) _ q le_rfl)
lemma 𝓇 {n c m : ℕ} (e : 0 < n)
    (f : 4 * c ≤ n) (d : 4 * c ^ 2 * m ≤ n ^ 2) :
    2 * (c * m / n) * (c * m / n + 1) ≤ m := by
  let k := c * m / n
  have Η : k * n ≤ c * m := ĩ _ _
  have a : (k + 1) * n ≤ c * m + n := by grind
  have b : 2 * c * (c * m + n) ≤ n * n := by nlinarith
  apply ğ _ (Nat.mul_pos e e)
  calc
    (2 * k * (k + 1)) * (n * n) = 2 * ((k * n) * ((k + 1) * n)) := by ring
    _ ≤ 2 * ((c * m) * (c * m + n)) :=
      Û 2 (Ĝ Η a)
    _ = m * (2 * c * (c * m + n)) := by ring
    _ ≤ m * (n * n) := Û m b
lemma 𝕣 {n t : ℕ} {F : Ð n}
    (c : 1 ≤ t) (d : Ö F t) (v : Fin n) :
    #{e ∈ F | v ∈ e} ≤ (n - 1).choose (t - 1) := by
  calc
    #{e ∈ F | v ∈ e} ≤ #(((Ê : Ñ n).powersetCard t).filter
          (fun e ↦ {v} ⊆ e)) := by
      apply Ú
      intro e a
      have ⟨a, b⟩ := Ø.1 a
      exact Ø.2
        ⟨Ü.2 ⟨ò _, d e a⟩,
          ŀ.2 b⟩
    _ = (n - 1).choose (t - 1) := by
      simpa using card_filter_powersetCard_subset
        ({v} : Ñ n) Ê t (ò _) (by simpa using c)
lemma æå {n t c : ℕ} {F : Ð n}
    (o : 0 < n) (r : 2 ≤ t) (p : 4 * c ≤ n) (q : Ö F t) (v : Fin n)
    (a : 4 * c ^ 2 * ((n - 1).choose (t - 1) - #{e ∈ F | v ∈ e}) ≤ n ^ 2)
    (l :
      let m := (n - 1).choose (t - 1) - #{e ∈ F | v ∈ e}
      let k := c * m / n
      t * #{e ∈ F | v ∉ e} ≤ m + (n - 1) + 2 * k * (k + 1)) :
    #F ≤ (n - 1).choose (t - 1) + (n - 1) / t := by
  let b := #{e ∈ F | v ∈ e}
  let d := #{e ∈ F | v ∉ e}
  let m := (n - 1).choose (t - 1) - b
  have j := 𝓇 o p a
  have f : t * d ≤ (n - 1) + t * m := by nlinarith
  have g : d ≤ ((n - 1) + t * m) / t :=
    (ľ (by omega)).2 (by simpa [Nat.mul_comm] using f)
  rw [Nat.add_mul_div_left _ _ (by omega)] at g
  have i := 𝕣 (by omega) q v
  have h : b + d = #F := ü (s := F) (v ∈ ·)
  omega
def êä : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∀ F : Ð n, Ö F t → ¬ Õ F →
      (n - 1).choose (t - 1) + (n - 1) / t ≤ #F →
      ∃ v : Fin n,
        (↑((n - 1).choose (t - 1) - #{e ∈ F | v ∈ e}) : ℝ) ≤
          δ * ↑((n - 1).choose (t - 1))

def éç : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ F : Ð n, Ö F t → ¬ Õ F →
      (n - 1).choose (t - 1) + (n - 1) / t ≤ #F → ∀ v : Fin n,
        let s := (n - 1).choose (t - 1)
        let m := s - #{e ∈ F | v ∈ e}
        let c := 4 * t ^ (2 * t)
        (m : ℝ) ≤ δ * (s : ℝ) → 4 * c ^ 2 * m ≤ n ^ 2

def êá : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ᶠ n : ℕ in atTop,
    ∀ F : Ð n, Ö F t → ¬ Õ F →
      ∀ v : Fin n,
        let m := (n - 1).choose (t - 1) - #{e ∈ F | v ∈ e}
        let c := 4 * t ^ (2 * t)
        let k := c * m / n
        4 * c ^ 2 * m ≤ n ^ 2 →
          t * #{e ∈ F | v ∉ e} ≤ m + (n - 1) + 2 * k * (k + 1)

lemma éè : êä → éç → êá → type_of% @Erdos643.erdos_643.variants.exact_t_ge_four := by
  intro e a f t q
  have ⟨δ, u, g⟩ := a t q
  let c := 4 * t ^ (2 * t)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_ge_atTop (4 * c),
    e t q δ u, g, f t q] with n y x k j m
  have r := 𝓙 n t (by omega) (by omega)
  refine le_antisymm ?_ r
  have ⟨F, p, b, o⟩ := Erdos643.exists_avoiding_maximizer n t
  have l : #F = Hypergraph.extremalNumber n t (fun H ↦ ¬ H.HasRepeatedDisjointUnion) := by
    unfold Erdos643.forcingThreshold at o
    omega
  have i : (n - 1).choose (t - 1) + (n - 1) / t ≤ #F := by omega
  have ⟨v, w⟩ := k F p b i
  have d := j F p b i v w
  have h := m F p b v d
  rw [← l]
  exact æå (c := c) (by omega) (by omega) x p v d h
end

end

section

section

open Filter
open scoped Topology

lemma 𝒜 {n k : ℕ} (e : 0 < n) (d : 2 * k ≤ n) :
    (n : ℝ) ^ k ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) * (((n - 1).choose k : ℕ) : ℝ) := by
  have a : n ≤ 2 * (n - k) := by omega
  have b : (n - k) ^ k ≤ (n - 1).descFactorial k := by
    simpa [ň (show 1 ≤ n by omega)] using
      (n - 1).pow_sub_le_descFactorial k
  have c : n ^ k ≤ 2 ^ k * k.factorial * (n - 1).choose k := by
    calc
      n ^ k ≤ (2 * (n - k)) ^ k := û a k
      _ = 2 ^ k * (n - k) ^ k := ı _ _ _
      _ ≤ 2 ^ k * (n - 1).descFactorial k := Û _ b
      _ = _ := by rw [Ĥ, ħ]
  exact_mod_cast c
lemma àå {t : ℕ} (L : 4 ≤ t) {δ K : ℝ} (j : 0 < δ) (l : 0 < K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {ε u m : ℝ}, ε ≤ ε₀ → 0 ≤ u → u ≤ ε * (n : ℝ) →
        let S : ℝ := ((n - 1).choose (t - 1) : ℕ)
        δ * S < m →
        u ≤ (n : ℝ) / (50 * (t : ℝ) ^ (4 * t + 3)) ∧
        K * u ^ (t - 1) ≤ m ∧ ε * S ≤ m / (2 * (t : ℝ)) ∧
        (n : ℝ) * Real.log n < m := by
  let k := t - 1; let D : ℝ := 2 ^ k * k.factorial
  let A : ℝ := 50 * (t : ℝ) ^ (4 * t + 3); let B : ℝ := 2 * (t : ℝ)
  let ε₀ := min 1 (min (1 / A) (min (δ / B) (δ / (K * D))))
  have o : 0 < D := by positivity
  have z : 0 < A := by positivity
  have y : 0 < B := by positivity
  have i₀ : 0 < ε₀ := lt_min one_pos (lt_min (one_div_pos.2 z) (lt_min (div_pos j y) (div_pos j (Ń l o))))
  have J : ε₀ ≤ 1 := ķ _ _
  have I : ε₀ ≤ 1 / A := (Ġ _ _).trans (ķ _ _)
  have H : ε₀ ≤ δ / B := (Ġ _ _).trans ((Ġ _ _).trans (ķ _ _))
  have G : ε₀ ≤ δ / (K * D) := (Ġ _ _).trans ((Ġ _ _).trans (Ġ _ _))
  have f := ((by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0)).comp tendsto_natCast_atTop_atTop).eventually
    (Iio_mem_nhds (div_pos j o))
  refine ⟨ε₀, i₀, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * k), f] with n a c ε u m i F v
  dsimp only
  intro C
  let S : ℝ := ((n - 1).choose k : ℕ)
  have p : (1 : ℝ) ≤ n := by exact_mod_cast (show 0 < n by omega)
  have h : u ≤ ε₀ * n := v.trans (by nlinarith)
  have b : (n : ℝ) ^ k ≤ D * S := 𝒜 (by omega) a
  have w : ε₀ * B ≤ δ := (ă y).1 H
  have E : ε₀ * (K * D) ≤ δ := (ă (Ń l o)).1 G
  have d : Real.log n < (δ / D) * n := (div_lt_iff₀ (by linarith)).1 c
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (ă z).1 I; rw [ă z]; nlinarith
  · have g : u ^ k ≤ (ε₀ * n) ^ k := Ĺ F h _
    have r : ε₀ ^ k ≤ ε₀ := pow_le_of_le_one i₀.le J (by omega)
    rw [ı] at g
    nlinarith [Þ g l.le, ó (Þ r l.le) (show (0 : ℝ) ≤ (n : ℝ) ^ k by positivity),
      Þ b (show (0 : ℝ) ≤ K * ε₀ by positivity)]
  · rw [ă y]; nlinarith [ó i (show (0 : ℝ) ≤ S * B by positivity), ó w (show (0 : ℝ) ≤ S by positivity)]
  · have q : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ k := pow_le_pow_right₀ p (by omega)
    have e : 0 < δ / D := div_pos j o
    have : (δ / D) * (D * S) = δ * S := by field_simp
    nlinarith [mul_lt_mul_of_pos_left d (show (0 : ℝ) < n by linarith),
      Þ q e.le, Þ b e.le]
lemma 𝕖 {V : Type*} [Â V] [Ã V]
    {G : Ô V} {W : À V}
    {v : V} {t : ℕ}
    (c : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ S : À V, #S = t - 1 →
      x ∉ S → y ∉ S → insert x S ∈ G → insert y S ∈ G → v ∈ S) :
    let U := Finset.univ.erase v \ W
    let H := {E ∈ G | v ∉ E}
    ∀ S : À V, #S = t - 1 →
      #((Finset.univ.filter (fun x ↦ x ∉ S ∧ É x S ∈ H)) \ U) ≤ 1 := by
  intro U H S u
  let a := (Finset.univ.filter (fun x ↦ x ∉ S ∧ É x S ∈ H)) \ U
  have d {x} (l : x ∈ a) : x ∈ W ∧ x ∉ S ∧ É x S ∈ G ∧ v ∉ S := by
    have ⟨b, p⟩ := Finset.mem_sdiff.1 l
    have ⟨_, f, k⟩ := Finset.mem_filter.1 b
    have ⟨g, q⟩ := Finset.mem_filter.1 k
    have e : x ∈ W := by grind
    exact ⟨e, f, g, fun r ↦ q (Finset.mem_insert_of_mem r)⟩
  apply Finset.card_le_one.2
  intro x l y o
  by_contra n
  have ⟨e, f, g, m⟩ := d l
  have ⟨h, i, j, _⟩ := d o
  exact m (c x e y h n S u f i g j)
lemma 𝓤 {V : Type*} [Â V] [Ã V]
    (v : V) (W : À V) :
    #(Finset.univ.erase v \ W) ≤ Fintype.card V - #W := by
  rw [← Finset.card_univ, ← Finset.card_sdiff_of_subset (Finset.subset_univ W)]
  exact Finset.card_le_card
    (Finset.sdiff_subset_sdiff_left W (Finset.erase_subset v Finset.univ))

def êà : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ F : Ð n, Ö F t → ¬ Õ F →
      ∃ G : Ð n, G ⊆ F ∧ Ö G t ∧
        ¬ Õ G ∧
        (#F : ℝ) ≤ (#G : ℝ) + ε * (((n - 1).choose (t - 1) : ℕ) : ℝ) ∧
        (∀ x y : Fin n, x ≠ y → ∃ v : Fin n, ∀ S : Ñ n, #S = t - 1 → x ∉ S → y ∉ S → insert x S ∈ G → insert y S ∈ G → v ∈ S)

def éõ : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ γ : ℝ, 0 < γ → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : Ð n, Ö G t → ¬ Õ G →
      (1 - ε) * (((n - 1).choose (t - 1) : ℕ) : ℝ) ≤ (#G : ℝ) →
      (∀ x y : Fin n, x ≠ y → ∃ v : Fin n, ∀ S : Ñ n, #S = t - 1 → x ∉ S → y ∉ S → insert x S ∈ G → insert y S ∈ G → v ∈ S) →
      ∃ (v : Fin n) (W : Ñ n), (n : ℝ) - (#W : ℝ) ≤ γ * (n : ℝ) ∧
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ S : Ñ n, #S = t - 1 →
          x ∉ S → y ∉ S → insert x S ∈ G → insert y S ∈ G → v ∈ S)

def éô : Prop :=
  ∃ K : ℕ → ℕ, (∀ t : ℕ, 4 ≤ t → 0 < K t) ∧
    ∀ t : ℕ, 4 ≤ t → ∀ᶠ n : ℕ in atTop,
      ∀ G : Ð n, Ö G t → ¬ Õ G →
        ∀ (v : Fin n) (U : Ñ n), U ⊆ Finset.univ.erase v →
          let H := {E ∈ G | v ∉ E}
          let m := (n - 1).choose (t - 1) - #{E ∈ G | v ∈ E}
          (2 * t - 1) * m ≤ 2 * t * #H →
          (#U : ℝ) ≤ (n : ℝ) / (50 * (t : ℝ) ^ (4 * t + 3)) →
          ((K t : ℕ) : ℝ) * (#U : ℝ) ^ (t - 1) ≤ (m : ℝ) →
          (∀ S : Ñ n, #S = t - 1 →
            #((Finset.univ.filter (fun x ↦ x ∉ S ∧ insert x S ∈ H)) \ U) ≤ 1) →
          (m : ℝ) ≤ (n : ℝ) * Real.log n

lemma äå : êà → éõ → éô →
    ∀ t : ℕ, 4 ≤ t → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∀ F : Ð n, Ö F t → ¬ Õ F →
        (n - 1).choose (t - 1) ≤ #F → ∃ v : Fin n,
          ((((n - 1).choose (t - 1) - #(F.filter fun E ↦ v ∈ E) : ℕ)) : ℝ) ≤
            δ * ((n - 1).choose (t - 1) : ℝ) := by
  intro h e a t g δ J
  have ⟨K, V, a⟩ := a
  have x : (0 : ℝ) < K t := by exact_mod_cast V t g
  have ⟨γ, D, j⟩ := àå g J x
  have ⟨ε, I, e⟩ := e t g γ D
  let η := min γ ε
  filter_upwards [h t g η (lt_min D I), e, a t g, j] with n Y Z C u F X l T
  let S := (n - 1).choose (t - 1)
  have ⟨G, B, f, b, A, z⟩ := Y F X l
  have y : (1 - η) * (S : ℝ) ≤ (#G : ℝ) := by
    have : (S : ℝ) ≤ #F := by exact_mod_cast T
    linarith
  have ⟨v, W, o, p⟩ := Z G f b
    ((ó (sub_le_sub_left (Ġ _ _) 1) (by positivity)).trans y) z
  let U := univ.erase v \ W; let H := {E ∈ G | v ∉ E}; let d := #{E ∈ G | v ∈ E}; let m := S - d
  have Q := 𝕣 (by omega) f v
  have P : (d : ℝ) + m = S := by exact_mod_cast (show d + m = S by dsimp [m]; omega)
  have R : (d : ℝ) + #H = #G := by exact_mod_cast ü (s := G) (v ∈ ·)
  have q : (#U : ℝ) ≤ n - #W := by
    have L : #W ≤ n := by simpa using card_le_univ W
    rw [← Ģ L]; exact_mod_cast (show #U ≤ n - #W by simpa [U] using 𝓤 v W)
  have c : (m : ℝ) ≤ δ * S := by
    by_contra! O
    have ⟨M, i, w, r⟩ := u (ε := γ) le_rfl (by positivity) (q.trans o) O
    have N := (ă (show (0 : ℝ) < 2 * t by positivity)).1
      ((ó (ķ γ ε) (show (0 : ℝ) ≤ S by positivity)).trans w)
    have k : (2 * t - 1) * m ≤ 2 * t * #H := by
      have : (((2 * t - 1) * m : ℕ) : ℝ) ≤ ((2 * t * #H : ℕ) : ℝ) := by
        push_cast [Ģ (show 1 ≤ 2 * t by omega)]; nlinarith
      exact_mod_cast this
    exact (not_lt_of_ge (C G f b v U ð k M i (𝕖 p))) r
  exact ⟨v, (show ((S - #(F.filter fun E ↦ v ∈ E) : ℕ) : ℝ) ≤ m by
    exact_mod_cast Nat.sub_le_sub_left (Ú (filter_subset_filter _ B)) S).trans c⟩
end

end

section

section

variable {n : ℕ}

lemma 𝒨 (k : ℕ) (T : Ñ n) :
    #((univ.powersetCard k).filter (fun S : Ñ n ↦ T ⊆ S)) ≤
      n ^ (k - #T) := by

  calc #((univ.powersetCard k).filter (fun S : Ñ n ↦ T ⊆ S))
      ≤ #(univ.powersetCard (k - #T) : Ð n) := by
        apply å (fun S ↦ S \ T)
        · intro S a
          rw [ę, Ø, Ü] at a
          rw [ę, Ü]
          refine ⟨ò _, ?_⟩
          rw [ù a.2, a.1.2]
        · intro S a d b h
          rw [ę, Ø, Ü] at a b
          have c : S \ T = d \ T := h
          rw [← đ a.2, ← đ b.2, c]
    _ = n.choose (k - #T) := by simp
    _ ≤ n ^ (k - #T) := ė _ _
lemma Ż {ι : Type*} (A : Ð n) (k p : ℕ) (I : À ι)
    (f : ι → Ñ n) (c : ∀ i ∈ I, #(f i) = p)
    (e : ∀ S ∈ A, #S = k ∧ ∃ i ∈ I, f i ⊆ S) :
    #A ≤ #I * n ^ (k - p) := by

  calc #A ≤ #(I.biUnion (fun i ↦
        (univ.powersetCard k).filter (fun S : Ñ n ↦ f i ⊆ S))) := by
        apply Ú
        intro S d
        have ⟨Η, i, b, a⟩ := e S d
        simp
        exact ⟨i, b, Η, a⟩
    _ ≤ ∑ i ∈ I, #((univ.powersetCard k).filter (fun S : Ñ n ↦ f i ⊆ S)) :=
        é
    _ ≤ ∑ _i ∈ I, n ^ (k - p) := by
        apply â
        intro i b
        have := 𝒨 k (f i)
        rwa [c i b] at this
    _ = #I * n ^ (k - p) := by simp
lemma ἓ {a b c : Fin n} (f : a ≠ b) (e : a ≠ c) (d : b ≠ c) :
    #({a, b, c} : Ñ n) = 3 := by grind
lemma çâ {k U : ℕ} (v0 : Fin n) (A : Ð n)
    (hcard : ∀ S ∈ A, #S = k) (hint : ∀ S ∈ A, ∀ S' ∈ A, (S ∩ S').Nonempty)
    (hne : A.Nonempty) (hns : ¬ ∃ v, ∀ S ∈ A, v ∈ S)
    (hmiss : ∀ v, U ≤ #{S ∈ A | v ∉ S}) (hU : k ^ 3 * n ^ (k - 3) < U) :
    ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ S ∈ A, (a ∈ S ∧ b ∈ S) ∨ (a ∈ S ∧ c ∈ S) ∨ (b ∈ S ∧ c ∈ S) := by
  have hk2 : k ^ 2 * n ^ (k - 3) ≤ k ^ 3 * n ^ (k - 3) := Ù _ (by cases k; simp; exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have hk1 : k * n ^ (k - 3) ≤ k ^ 3 * n ^ (k - 3) := Ù _ (by cases k; simp; exact (pow_one _).ge.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
  push Not at hns
  have hAbig : U ≤ #A := (hmiss v0).trans (Ú (Ě _ _))
  have hcov : ∃ a b, ∀ S ∈ A, a ∈ S ∨ b ∈ S := by
    by_contra! h2; have ⟨A1, hA1⟩ := hne
    choose! A2 hA2 using hns; choose! A3 hA3 using h2
    let I := A1.biUnion fun a ↦ (A2 a).biUnion fun b ↦ (A3 a b).image fun c ↦ (a, b, c)
    have hI : #I ≤ k ^ 3 := é.trans ((â fun a _ ↦ é.trans ((â fun b _ ↦ ċ.trans (hcard _ (hA3 a b).1).le).trans
      (by rw [õ, hcard _ (hA2 a).1, ï]))).trans (by rw [õ, hcard _ hA1, ï]; ring_nf; exact le_rfl))
    have hle : #A ≤ #I * n ^ (k - 3) := Ż A k 3 I (fun x ↦ {x.1, x.2.1, x.2.2})
      (fun x hx ↦ by simp only [I, ë, à] at hx; rcases hx with ⟨a, _, b, hb, c, hc, rfl⟩; dsimp
                     exact ἓ (fun h ↦ (hA2 a).2 (h ▸ hb)) (fun h ↦ (hA3 a b).2.1 (h ▸ hc)) (fun h ↦ (hA3 a b).2.2 (h ▸ hc)))
      (fun S hS ↦ by
        have ⟨a, ha⟩ := hint S hS A1 hA1; have ⟨b, hb⟩ := hint S hS (A2 a) (hA2 a).1
        have ⟨c, hc⟩ := hint S hS (A3 a b) (hA3 a b).1; rw [ã] at ha hb hc
        exact ⟨hcard S hS, (a, b, c), ë.2 ⟨a, ha.2, ë.2 ⟨b, hb.2, à.2 ⟨c, hc.2, rfl⟩⟩⟩,
          fun z hz ↦ by simp only [ñ, ê] at hz; rcases hz with rfl | rfl | rfl <;> tauto⟩)
    have := hle.trans (Ù _ hI); omega
  have ⟨a, b, hab⟩ := hcov
  have hab' : a ≠ b := by rintro rfl; have ⟨S, hS, ha⟩ := hns a; rcases hab S hS with h | h <;> exact ha h
  let Aa := {S ∈ A | b ∉ S}; let Ab := {S ∈ A | a ∉ S}
  have hAa_a : ∀ S ∈ Aa, a ∈ S := fun S h ↦ (hab S (Ø.1 h).1).resolve_right (Ø.1 h).2
  have hAb_b : ∀ S ∈ Ab, b ∈ S := fun S h ↦ (hab S (Ø.1 h).1).resolve_left (Ø.1 h).2
  have hAa_int : ∀ S1 ∈ Aa, ∀ S2 ∈ Aa, ((S1.erase a) ∩ (S2.erase a)).Nonempty := fun S1 h1 S2 h2 ↦ by
    by_contra hd; rw [Ċ] at hd
    have hle : #Ab ≤ #((S1.erase a) ×ˢ (S2.erase a)) * n ^ (k - 3) := Ż Ab k 3 _ (fun x ↦ {b, x.1, x.2})
      (fun x hx ↦ by
        rw [í] at hx
        exact ἓ (fun h ↦ (Ø.1 h1).2 (h ▸ ô hx.1)) (fun h ↦ (Ø.1 h2).2 (h ▸ ô hx.2))
          (fun h ↦ notMem_empty x.1 (hd ▸ ã.2 ⟨hx.1, h ▸ hx.2⟩)))
      (fun T hT ↦ by
        have ⟨s1, hs1⟩ := hint T (Ø.1 hT).1 S1 (Ø.1 h1).1; have ⟨s2, hs2⟩ := hint T (Ø.1 hT).1 S2 (Ø.1 h2).1
        rw [ã] at hs1 hs2
        exact ⟨hcard T (Ø.1 hT).1, (s1, s2), í.2 ⟨ÿ.2 ⟨fun h ↦ (Ø.1 hT).2 (h ▸ hs1.1), hs1.2⟩,
          ÿ.2 ⟨fun h ↦ (Ø.1 hT).2 (h ▸ hs2.1), hs2.2⟩⟩,
          fun z hz ↦ by simp only [ñ, ê] at hz; rcases hz with rfl | rfl | rfl; exacts [hAb_b T hT, hs1.1, hs2.1]⟩)
    have hc : #((S1.erase a) ×ˢ (S2.erase a)) ≤ k ^ 2 := by
      rw [Đ]; have := card_erase_le (s := S1) (a := a); have := card_erase_le (s := S2) (a := a)
      rw [hcard S1 (Ø.1 h1).1] at *; rw [hcard S2 (Ø.1 h2).1] at *; nlinarith
    have := hle.trans (Ù _ hc); have := hmiss a; dsimp [Ab] at *; omega
  have hAa_ne : (Ë Aa) := î.1 (by have := hmiss b; dsimp [Aa]; omega)
  have hcex : ∃ c, c ≠ a ∧ ∀ S ∈ Aa, c ∈ S := by
    by_contra! hno; choose! S2 hS2 using hno; have ⟨S1, hS1⟩ := hAa_ne
    let I := (S1.erase a).biUnion fun s ↦ ((S2 s).erase a).image fun s' ↦ (s, s')
    have hI : #I ≤ k ^ 2 := é.trans ((â fun s hs ↦ ċ.trans (card_erase_le.trans (hcard _ (Ø.1 (hS2 s (ÿ.1 hs).1).1).1).le)).trans
      (by rw [õ, ï]; have := card_erase_le (s := S1) (a := a); rw [hcard _ (Ø.1 hS1).1] at this; nlinarith))
    have hle : #Aa ≤ #I * n ^ (k - 3) := Ż Aa k 3 I (fun x ↦ {a, x.1, x.2})
      (fun x hx ↦ by simp only [I, ë, à] at hx; rcases hx with ⟨s, hs, s', hs', rfl⟩; dsimp
                     exact ἓ (ÿ.1 hs).1.symm (ÿ.1 hs').1.symm (by rintro rfl; exact (hS2 s (ÿ.1 hs).1).2 (ô hs')))
      (fun S hS ↦ by
        have ⟨s, hs⟩ := hAa_int S hS S1 hS1; rw [ã] at hs
        have ⟨s', hs'⟩ := hAa_int S hS (S2 s) (hS2 s (ÿ.1 hs.1).1).1; rw [ã] at hs'
        exact ⟨hcard S (Ø.1 hS).1, (s, s'), ë.2 ⟨s, hs.2, à.2 ⟨s', hs'.2, rfl⟩⟩,
          fun z hz ↦ by simp only [ñ, ê] at hz; rcases hz with rfl | rfl | rfl; exacts [hAa_a S hS, ô hs.1, ô hs'.1]⟩)
    have := hle.trans (Ù _ hI); have := hmiss b; dsimp [Aa] at *; omega
  have ⟨c, hca, hcAa⟩ := hcex
  have hcb : c ≠ b := by rintro rfl; have ⟨S1, hS1⟩ := hAa_ne; exact (Ø.1 hS1).2 (hcAa S1 hS1)
  have hcAb : ∀ T ∈ Ab, c ∈ T := by
    by_contra! hno; have ⟨T0, hT0, hcT0⟩ := hno
    have hle : #Aa ≤ #T0 * n ^ (k - 3) := Ż Aa k 3 T0 (fun s ↦ {a, c, s})
      (fun s hs ↦ ἓ hca.symm (fun h ↦ (Ø.1 hT0).2 (h ▸ hs)) (fun h ↦ hcT0 (h ▸ hs)))
      (fun S hS ↦ by
        have ⟨s, hs⟩ := hint S (Ø.1 hS).1 T0 (Ø.1 hT0).1; rw [ã] at hs
        exact ⟨hcard S (Ø.1 hS).1, s, hs.2, fun z hz ↦ by simp only [ñ, ê] at hz; rcases hz with rfl | rfl | rfl; exacts [hAa_a S hS, hcAa S hS, hs.1]⟩)
    rw [hcard T0 (Ø.1 hT0).1] at hle; have := hmiss b; dsimp [Aa] at *; omega
  refine ⟨a, b, c, hab', hca.symm, hcb.symm, fun S hS ↦ ?_⟩
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S; exact Å ⟨ha, hb⟩; exact Æ (Å ⟨ha, hcAa S (Ø.2 ⟨hS, hb⟩)⟩)
  · exact Æ (Æ ⟨(hab S hS).resolve_left ha, hcAb S (Ø.2 ⟨hS, ha⟩)⟩)

def 𝒡 (R : Ð n) (u v : Fin n) : Prop :=
  ∃ P Q : Ñ n, Disjoint P Q ∧ u ∉ P ∧ v ∉ P ∧ u ∉ Q ∧ v ∉ Q ∧
    insert u P ∈ R ∧ insert v P ∈ R ∧ insert u Q ∈ R ∧ insert v Q ∈ R

lemma æã {m q : ℕ} (M : 0 < n) (Y : 1 ≤ m) (R : Ð n)
    (V : ∀ S ∈ R, #S = m) (J : q * n ^ (m - 1) ≤ #R) :
    q ^ 2 ≤ #(univ.offDiag.filter (fun p : Fin n × Fin n ↦ 𝒡 R p.1 p.2)) + m * n := by
  let i : Ð n := univ.powersetCard (m - 1)
  let Ş : Ñ n → Ñ n := fun P ↦ {u ∈ (univ : Ñ n) | u ∉ P ∧ insert u P ∈ R}
  let j := univ.offDiag.filter fun p : Ç n × Ç n ↦ 𝒡 R p.1 p.2
  let O : À (Ç n × Ç n) := (Î univ)
  have x : #i ≤ n ^ (m - 1) := by simpa [i] using ė n (m - 1)
  have o : #R ≤ ∑ P ∈ i, #(Ş P) := by
    rw [← İ]
    have k : ∀ S ∈ R, (Ë S) := fun S h ↦ î.1 (by rw [V S h]; omega)
    apply å (fun S ↦ if h : (Ë S) then (⟨S.erase h.choose, h.choose⟩ : Σ _ : Ñ n, Ç n) else ⟨∅, ⟨0, M⟩⟩)
    · intro S E
      simp only [dif_pos (k S E), coe_sigma, Set.mem_sigma_iff, ę, i, Ş, Ü, ò, ä, Ø, Ý]
      exact ⟨by grind, ĺ _ _, by rwa [þ (k S E).choose_spec]⟩
    · intro S E T D h
      simp only [dif_pos (k S E), dif_pos (k T D), Sigma.mk.inj_iff] at h
      rw [← þ (k S E).choose_spec, ← þ (k T D).choose_spec, h.1, eq_of_heq h.2]
  have l : ∑ P ∈ i, #(Ş P) ≤ n ^ (m - 1) * n :=
    (â fun P _ ↦ (Ú (ò _)).trans (by rw [ú, è])).trans (by rw [õ, ï]; exact Ù _ x)
  have I : ∀ P, #(Ş P) ^ 2 = #((Ş P).offDiag) + #(Ş P) := fun P ↦ by
    rw [offDiag_card, sq]; have := Nat.le_mul_self #(Ş P); omega
  let G : Ç n × Ç n → ℕ := fun p ↦ #{P ∈ i | p ∈ (Ş P).offDiag}
  have w : ∑ P ∈ i, #((Ş P).offDiag) = ∑ p ∈ O, G p :=
    calc ∑ P ∈ i, #((Ş P).offDiag) = ∑ P ∈ i, ∑ p ∈ O, if p ∈ (Ş P).offDiag then 1 else 0 :=
          ö rfl fun P _ ↦ by rw [← ā]; congr 1; ext p; exact ⟨by grind, by simp⟩
      _ = ∑ p ∈ O, ∑ P ∈ i, if p ∈ (Ş P).offDiag then 1 else 0 := Ī
      _ = ∑ p ∈ O, G p := ö rfl fun p _ ↦ by rw [← ā]
  have C : ∀ p ∈ {p ∈ O | ¬ 𝒡 R p.1 p.2}, G p ≤ (m - 1) * n ^ (m - 2) := fun p U ↦ by
    let y := {P ∈ i | p ∈ (Ş P).offDiag}
    have v : ∀ P ∈ y, #P = m - 1 ∧ p.1 ∉ P ∧ insert p.1 P ∈ R ∧ p.2 ∉ P ∧ insert p.2 P ∈ R := fun P r ↦ by
      simp only [y, Ø, i, Ü, ò, ä, Ă, Ş, Ý] at r; exact ⟨r.1, r.2.1.1, r.2.1.2, r.2.2.1.1, r.2.2.1.2⟩
    have B : ∀ P ∈ y, ∀ Q ∈ y, (P ∩ Q).Nonempty := fun P r Q W ↦ by
      by_contra N; rw [Ċ, ← ě] at N
      have ⟨_, a, b, c, d⟩ := v P r; have ⟨_, e, f, g, h⟩ := v Q W
      exact (Ø.1 U).2 ⟨P, Q, N, a, c, e, g, b, d, f, h⟩
    rcases y.eq_empty_or_nonempty with Z | ⟨K, F⟩
    · grind
    · have := Ż y (m - 1) 1 K (fun z ↦ {z}) (fun _ _ ↦ Ĵ _) (fun P r ↦ ⟨(v P r).1, by
        have ⟨z, hz⟩ := B P r K F; rw [ã] at hz; exact ⟨z, hz.2, ŀ.2 hz.1⟩⟩)
      rw [(v K F).1] at this; simpa [Nat.sub_sub] using this
  have t : ∑ p ∈ O, G p ≤ #j * n ^ (m - 1) + (m - 1) * n ^ m := by
    rw [← sum_filter_add_sum_filter_not O (fun p ↦ 𝒡 R p.1 p.2)]
    refine Ŏ ((â fun p _ ↦ (Ú (Ě _ _)).trans x).trans (by rw [õ, ï]))
      ((â C).trans (by
        rw [õ, ï]
        have X : #{p ∈ O | ¬ 𝒡 R p.1 p.2} ≤ n * n := (Ú (Ě _ _)).trans (by rw [offDiag_card, ú, è]; exact ġ _ _)
        refine (Ù _ X).trans ?_
        rcases Nat.lt_or_ge m 2 with h | h
        · grind
        · rw [show n ^ m = n * n * n ^ (m - 2) by rw [← pow_two, ← pow_add]; congr 1; omega]; ring_nf; exact le_rfl))
  have A : 0 < n ^ (m - 1) := ł M _
  have H : q ^ 2 * (n ^ (m - 1) * n ^ (m - 1)) ≤ (#j + m * n) * (n ^ (m - 1) * n ^ (m - 1)) :=
    calc q ^ 2 * (n ^ (m - 1) * n ^ (m - 1)) = (q * n ^ (m - 1)) ^ 2 := by ring
      _ ≤ #R ^ 2 := û J 2
      _ ≤ (∑ P ∈ i, #(Ş P)) ^ 2 := û o 2
      _ ≤ #i * ∑ P ∈ i, #(Ş P) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ n ^ (m - 1) * (∑ p ∈ O, G p + ∑ P ∈ i, #(Ş P)) := by
          rw [ö rfl fun P _ ↦ I P, ď, w]; exact Ù _ x
      _ ≤ n ^ (m - 1) * (#j * n ^ (m - 1) + (m - 1) * n ^ m + n ^ (m - 1) * n) := Û _ (Ŏ t l)
      _ = (#j + m * n) * (n ^ (m - 1) * n ^ (m - 1)) := by
          rw [show n ^ m = n ^ (m - 1) * n by rw [← pow_succ]; congr 1; omega]
          obtain ⟨L, rfl⟩ : ∃ L, m = L + 1 := ⟨m - 1, by omega⟩; simp; ring
  exact ğ H (Nat.mul_pos A A)
def 𝕦 (t : ℕ) (G : Ð n) (x y : Fin n) : Ð n :=
  (univ.powersetCard (t - 1)).filter
    (fun S ↦ x ∉ S ∧ y ∉ S ∧ insert x S ∈ G ∧ insert y S ∈ G)

def 𝕎 (A : Ð n) : Prop := ∃ v, ∀ S ∈ A, v ∈ S

def âæ (t : ℕ) (G : Ð n) : ℕ := #(univ.offDiag.filter (fun p : Fin n × Fin n ↦ ¬ 𝕎 (𝕦 t G p.1 p.2)))

lemma Ű {t : ℕ} {G : Ð n} {x y : Fin n} {S : Ñ n} :
    S ∈ 𝕦 t G x y ↔ #S = t - 1 ∧ x ∉ S ∧ y ∉ S ∧ insert x S ∈ G ∧ insert y S ∈ G := by simp_all [𝕦]
lemma 𝓨 {t : ℕ} {G a : Ð n} (h : a ⊆ G) (x y : Fin n) :
    𝕦 t a x y ⊆ 𝕦 t G x y := by grind [𝕦, Ű]
lemma âç {A a : Ð n} (h : a ⊆ A) (d : 𝕎 A) : 𝕎 a := by
  have ⟨v, b⟩ := d
  exact ⟨v, fun S c ↦ b S (h c)⟩
lemma ãæ {t : ℕ} {G c : Ð n} (h : c ⊆ G)
    (Q : À (Fin n × Fin n))
    (e : ∀ p ∈ Q, p.1 ≠ p.2 ∧ ¬ 𝕎 (𝕦 t G p.1 p.2) ∧ 𝕎 (𝕦 t c p.1 p.2)) :
    âæ t c + #Q ≤ âæ t G := by
  unfold âæ
  rw [← ø]
  · apply Ú
    intro p a
    rw [Ć] at a
    simp at a ⊢
    rcases a with a | a
    · exact ⟨a.1, fun d ↦ a.2 (âç (𝓨 h _ _) d)⟩
    · grind
  · rw [á]
    intro p a b
    simp at a
    exact a.2 (e p b).2.2
lemma èå (t : ℕ) (G : Ð n) : âæ t G ≤ n * n := by
  unfold âæ
  calc _ ≤ #((Î univ) : À (Ç n × Ç n)) := Ú (Ě _ _)
    _ ≤ n * n := by rw [offDiag_card, ú, è]; exact ġ _ _

lemma àð {G F : Ð n} (h : G ⊆ F) :
    Õ G → Õ F := by
  rintro ⟨A, e, B, d, C, c, D, b, a⟩
  exact ⟨A, h e, B, h d, C, h c, D, h b, a⟩
lemma áé {t : ℕ} (E : 2 ≤ t) {F G : Ð n} (b : G ⊆ F)
    (D : ¬ Õ F) {x y : Fin n} (j : x ≠ y)
    {S f : Ñ n} (A : S ∈ 𝕦 t G x y) (o : f ∈ 𝕦 t G x y) :
    (S ∩ f).Nonempty := by
  rw [Ű] at A o
  have ⟨C, q, B, k, g⟩ := A
  have ⟨w, u, i, d, c⟩ := o
  by_contra l
  rw [Ċ, ← ě] at l
  have z : S ≠ f := by grind
  have v : ∀ {a : Ç n} {T p : Ñ n}, a ∉ T → a ∉ p →
      insert a T = insert a p → T = p := by
    intro a T p r m h
    rw [← erase_insert r, ← erase_insert m, h]
  apply D
  refine ⟨insert x S, b k, insert y f, b c, insert y S, b g,
    insert x f, b d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · grind
  · grind
  · grind
  · intro h
    have : x ∈ insert y S := h ▸ ć x S
    rw [ñ] at this
    rcases this with e | e
    exacts [j e, q e]
  · grind
  · grind
  · intro h
    have : y ∈ insert x f := h ▸ ć y f
    rw [ñ] at this
    rcases this with e | e
    exacts [j e.symm, i e]
section

variable {t U B : ℕ} {F G : Ð n}

lemma 𝕓
    (k : #F + U * âæ t G ≤ #G + B)
    (b : ∀ a ⊆ G, #F + U * âæ t a ≤ #a + B → #G ≤ #a)
    {a : Ð n} (c : a ⊆ G) {j : ℕ} (i : 1 ≤ j)
    (h : âæ t a + j ≤ âæ t G) (e : #G < #a + U * j) : False := by
  have f : #F + U * âæ t a ≤ #a + B := by nlinarith
  have g := b a c f
  have d : a ≠ G := by grind
  have := card_lt_card (ssubset_of_subset_of_ne c d)
  omega
lemma åò
    (q : #F + U * âæ t G ≤ #G + B)
    (e : ∀ b ⊆ G, #F + U * âæ t b ≤ #b + B → #G ≤ #b)
    {x y : Fin n} (f : x ≠ y) (h : ¬ 𝕎 (𝕦 t G x y)) (v : Fin n) :
    U ≤ #((𝕦 t G x y).filter (v ∉ ·)) := by
  by_contra! i
  let o := ((𝕦 t G x y).filter (v ∉ ·)).image (É x)
  set b := G \ o with r
  have a : b ⊆ G := ð
  have c : 𝕎 (𝕦 t b x y) := by
    refine ⟨v, fun S k ↦ ?_⟩
    by_contra g
    have j : S ∈ 𝕦 t G x y := 𝓨 a x y k
    rw [Ű] at k
    have : É x S ∈ o := à.2 ⟨S, Ø.2 ⟨j, g⟩, rfl⟩
    exact (æ.1 k.2.2.2.1).2 this
  have l : âæ t b + 1 ≤ âæ t G := by
    have := ãæ a {(x, y)} (by
      intro p m
      rw [ê] at m
      subst m
      exact ⟨f, h, c⟩)
    simpa using this
  have d : #G < #b + U * 1 := by grind
  exact 𝕓 q e a le_rfl l d
lemma æó (A : 4 ≤ t) (r : 0 < n) (y : ¬ Õ F) (q : G ⊆ F)
    (x : #F + U * âæ t G ≤ #G + B)
    (d : ∀ G' ⊆ G, #F + U * âæ t G' ≤ #G' + B → #G ≤ #G')
    (w : (t - 1) ^ 3 * n ^ (t - 4) < U) (p : Fin n × Fin n) :
    ∃ R : Ñ n, #R ≤ 3 ∧
      (p.1 ≠ p.2 → ∀ S ∈ 𝕦 t G p.1 p.2, #R < 2 * #(S ∩ R)) := by

  by_cases l : p.1 = p.2
  · exact ⟨∅, by simp, fun h ↦ absurd l h⟩
  by_cases j : 𝕎 (𝕦 t G p.1 p.2)
  · have ⟨v, z⟩ := j
    refine ⟨{v}, by simp, fun _ S i ↦ ?_⟩
    have : S ∩ {v} = {v} := by simp_all
    rw [this]; simp
  · have m : (𝕦 t G p.1 p.2).Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro he
      exact j ⟨⟨0, r⟩, by simp [he]⟩
    have ⟨a, b, c, g, f, e, u⟩ := çâ (k := t - 1) (U := U) ⟨0, r⟩ (𝕦 t G p.1 p.2)
      (fun S i ↦ (Ű.1 i).1)
      (fun S i D o ↦ áé (by omega) q y l i o)
      m j (åò x d l j)
      (by have : t - 1 - 3 = t - 4 := by omega
          rw [this]; exact w)
    refine ⟨{a, b, c}, by rw [ἓ g f e], fun _ S i ↦ ?_⟩
    rw [ἓ g f e]
    have C : 2 ≤ #(S ∩ {a, b, c}) := by grind
    omega
end

lemma 𝓔 {b a R : Ñ n} (f : #R < 2 * #(b ∩ R))
    (e : #R < 2 * #(a ∩ R)) : ∃ z, z ∈ b ∧ z ∈ a ∧ z ∈ R := by

  obtain ⟨z, c⟩ : ((b ∩ R) ∩ (a ∩ R)).Nonempty := by
    rw [← î]
    have h := Ē (b ∩ R) (a ∩ R)
    have d : #((b ∩ R) ∪ (a ∩ R)) ≤ #R :=
      Ú (ŉ ē ē)
    omega
  simp only [ã] at c
  exact ⟨z, c.1.1, c.2.1, c.1.2⟩
lemma Ἅ {t : ℕ} {G : Ð n} {x y : Fin n}
    (c : ¬ 𝕎 (𝕦 t G x y)) {R : Ñ n} (h : #R ≤ 3)
    (e : ∀ S ∈ 𝕦 t G x y, #R < 2 * #(S ∩ R)) : #R = 3 := by

  by_contra j
  apply c
  rcases Nat.lt_or_ge #R 1 with Υ | l
  · have d : #R = 0 := by omega
    refine ⟨x, fun S a ↦ ?_⟩
    have := e S a
    rw [d] at this
    have m : #(S ∩ R) ≤ #R := Ú ē
    omega
  · have ⟨w, g⟩ := î.1 (show 0 < #R by omega)
    rcases Nat.lt_or_ge #R 2 with i | k
    · refine ⟨w, fun S a ↦ ?_⟩
      have := e S a
      have ⟨z, b⟩ := î.1 (show 0 < #(S ∩ R) by omega)
      rw [ã] at b
      have : z = w := card_le_one.1 (by omega) z b.2 w g
      exact this ▸ b.1
    · refine ⟨w, fun S a ↦ ?_⟩
      have := e S a
      have f : S ∩ R = R := ç ē (by omega)
      have : w ∈ S ∩ R := by grind
      exact (ã.1 this).1
lemma 𝒶 {S R : Ñ n} (a : #R = 3) (h : #R < 2 * #(S ∩ R)) :
    2 ≤ #(S ∩ R) := by omega
lemma ææ {t : ℕ} (f : 4 ≤ t) {G : Ð n} {x y : Fin n}
    {R : Ñ n} (a : #R = 3)
    (e : ∀ S ∈ 𝕦 t G x y, #R < 2 * #(S ∩ R)) :
    #(𝕦 t G x y) ≤ 3 * n ^ (t - 3) := by

  have := Ż (𝕦 t G x y) (t - 1) 2 (R.powersetCard 2) id
    (fun T b ↦ (Ü.1 b).2) (by
      intro S d
      refine ⟨(Ű.1 d).1, ?_⟩
      have ⟨T, b, c⟩ := exists_subset_card_eq (𝒶 a (e S d))
      exact ⟨T, Ü.2 ⟨b.trans ē, c⟩,
        b.trans ĸ⟩)
  rw [Ď, a] at this
  have h : t - 1 - 2 = t - 3 := by omega
  rw [h] at this
  simpa using this
lemma 𝓎 {S R : Ñ n} {a b c : Fin n} (i : R = {a, b, c})
    (j : 2 ≤ #(S ∩ R)) (h : c ∉ S) : a ∈ S ∧ b ∈ S := by

  by_contra g
  have : S ∩ R ⊆ ({a, b} : Ñ n).filter (fun z ↦ z ∈ S) := by grind
  have f : #(({a, b} : Ñ n).filter (fun z ↦ z ∈ S)) ≤ 1 := by
    rw [card_le_one]
    intro z d w e
    simp at d e
    rcases d with ⟨rfl | rfl, d⟩ <;> rcases e with ⟨rfl | rfl, e⟩ <;> tauto
  have := Ú this
  omega
lemma æõ {t : ℕ} {G : Ð n} {x y w u v a b : Fin n}
    {P m l : Ñ n}
    (j : m ∈ 𝕦 t G x y) (k : l ∈ 𝕦 t G x y)
    (o : ∀ S ∈ 𝕦 t G x y, w ∉ S ∧ insert w S ∈ G)
    (c : m = insert a (insert b (insert u P)))
    (d : l = insert a (insert b (insert v P)))
    (q : a ∉ insert u P) (i : b ∉ insert u P)
    (p : a ∉ insert v P) (g : b ∉ insert v P)
    (_huv : u ≠ v) (C : u ∉ P) (A : v ∉ P) :
    insert w (insert a (insert b P)) ∈ 𝕦 t G u v := by
  have B : u ≠ b := fun h ↦ i (h ▸ ć u P)
  have z : v ≠ b := fun h ↦ g (h ▸ ć v P)
  have e : w ∉ É a (É b P) := by grind
  have f : u ∉ É a (É b P) := by grind
  rw [Ű]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ģ e]
    have r := (Ű.1 j).1
    rw [c, Ĭ b u, Ĭ a u, ģ f] at r
    exact r
  · grind
  · grind
  · rw [Ĭ u w, Ĭ u a, Ĭ u b, ← c]
    exact (o m j).2
  · rw [Ĭ v w, Ĭ v a, Ĭ v b, ← d]
    exact (o l k).2
section

variable {t U B q : ℕ} {F G : Ð n} (Rt : Fin n × Fin n → Ñ n)

def ἁ (z : Fin n) : ℕ := #(univ.offDiag.filter (fun p : Fin n × Fin n ↦ z ∈ Rt p))

def 𝒪 (q : ℕ) : Ñ n :=
  univ.filter (fun z ↦ q ^ 2 ≤ 4 * ἁ Rt z)

lemma æâ (μ : ∀ p, #(Rt p) ≤ 3) :
    #(𝒪 Rt q) * q ^ 2 ≤ 12 * (n * n) := by
  have a : ∑ z, ἁ Rt z ≤ 3 * (n * n) := by
    have c : ∑ z, ἁ Rt z =
        ∑ p ∈ ((Î univ) : À (Ç n × Ç n)), #(Rt p) := by
      unfold ἁ
      simp_rw [ā]
      rw [Ī]
      apply ö rfl
      intro p _
      rw [← ā]
      congr 1
      ext z; simp
    rw [c]
    calc _ ≤ ∑ _p ∈ ((Î univ) : À (Ç n × Ç n)), 3 := â (fun p _ ↦ μ p)
      _ ≤ 3 * (n * n) := by
          rw [õ, ï, offDiag_card, ú, è, Č]
          exact Û _ (ġ _ _)
  calc #(𝒪 Rt q) * q ^ 2 = ∑ _z ∈ 𝒪 Rt q, q ^ 2 := by simp
    _ ≤ ∑ z ∈ 𝒪 Rt q, 4 * ἁ Rt z := by
        apply â
        intro z b
        exact (Ø.1 b).2
    _ ≤ ∑ z, 4 * ἁ Rt z := sum_le_sum_of_subset (ò _)
    _ = 4 * ∑ z, ἁ Rt z := by rw [ĝ]
    _ ≤ 12 * (n * n) := by omega
lemma ãô {x y : Fin n} (c : ¬ 𝕎 (𝕦 t G x y)) (b : #(Rt (x, y)) = 3)
    (j : ∀ S ∈ 𝕦 t G x y, #(Rt (x, y)) < 2 * #(S ∩ Rt (x, y))) :
    x ∉ Rt (x, y) := by

  intro e
  apply c
  obtain ⟨w, h⟩ : ((Rt (x, y)).erase x).Nonempty := by
    rw [← î, ì e, b]; norm_num
  refine ⟨w, fun S f ↦ ?_⟩
  have k := j S f
  have g := (Ű.1 f).2.1
  have a : S ∩ Rt (x, y) ⊆ (Rt (x, y)).erase x := by grind
  have i : #((Rt (x, y)).erase x) = 2 := by rw [ì e, b]
  have d :=
    ç a (by rw [i]; omega)
  have : w ∈ S ∩ Rt (x, y) := d ▸ h
  exact (ã.1 this).1
variable (μ : ∀ p, #(Rt p) ≤ 3)
  (ν : ∀ p : Fin n × Fin n, p.1 ≠ p.2 → ∀ S ∈ 𝕦 t G p.1 p.2, #(Rt p) < 2 * #(S ∩ Rt p))

include μ ν in

lemma æá (ht : 4 ≤ t) (hn : 0 < n)
    (hP : #F + U * âæ t G ≤ #G + B)
    (M : ∀ G' ⊆ G, #F + U * âæ t G' ≤ #G' + B → #G ≤ #G')
    (Ι : q * n ^ (t - 4) ≤ U) (hq2 : 2 * (t - 3) * n ≤ q ^ 2)
    {x y : Fin n} (K : x ≠ y) (L : ¬ 𝕎 (𝕦 t G x y))
    {a b : Fin n} (ha : a ∈ Rt (x, y)) (hb : b ∈ Rt (x, y)) (V : a ≠ b) :
    a ∈ 𝒪 Rt q ∨ b ∈ 𝒪 Rt q := by
  let R := Rt (x, y)
  have Y := ν (x, y) K
  have α : #R = 3 := Ἅ L (μ _) Y
  obtain ⟨c, hc⟩ : ((R.erase a).erase b).Nonempty := by
    rw [← î, ì (ÿ.2 ⟨V.symm, hb⟩), ì ha, α]
    norm_num
  have hcb := (ÿ.1 hc).1
  have hcR : c ∈ R := ô (ô hc)
  have Z : R = {a, b, c} := by
    symm
    apply ç
    · grind
    · grind
  set ε := (𝕦 t G x y).filter (c ∉ ·) with Ο
  have o := åò hP M K L c
  have i : ∀ S ∈ ε, a ∈ S ∧ b ∈ S := by
    intro S e
    rw [Ο, Ø] at e
    exact 𝓎 Z (𝒶 α (Y S e.1)) e.2
  set 𝓡 := ε.image (fun S ↦ S \ {a, b}) with h𝓡
  have d : ∀ S ∈ ε, ({a, b} : Ñ n) ⊆ S := by
    intro S e z γ
    simp at γ
    rcases γ with rfl | rfl
    exacts [(i S e).1, (i S e).2]
  have h𝓡card : #𝓡 = #ε := by
    apply Ĩ
    intro S e S' Ν h
    have h' : S \ {a, b} = S' \ {a, b} := h
    rw [← đ (d S e), ← đ (d S' Ν), h']
  have h𝓡m : ∀ T ∈ 𝓡, #T = t - 3 := by
    intro T Κ
    obtain ⟨S, e, rfl⟩ := à.1 Κ
    rw [ù (d S e), card_pair V,
      (Ű.1 (Ø.1 e).1).1]
    omega
  
  have g : ∀ T ∈ 𝓡, ∃ S ∈ 𝕦 t G x y, S = É a (É b T) ∧ a ∉ T ∧ b ∉ T := by
    intro T Κ
    obtain ⟨S, e, rfl⟩ := à.1 Κ
    refine ⟨S, (Ø.1 e).1, ?_, by simp, by simp⟩
    ext z
    simp
    constructor
    · grind
    · grind
  have Δ := æã (m := t - 3) (q := q) hn (by omega) 𝓡 h𝓡m (by
    have : t - 3 - 1 = t - 4 := by omega
    rw [this, h𝓡card]; exact Ι.trans o)
  set C := univ.offDiag.filter (fun p : Ç n × Ç n ↦ 𝒡 𝓡 p.1 p.2) with k
  
  have r : ∀ (w : Ç n) (u v : Ç n) (P : Ñ n),
      (∀ S ∈ 𝕦 t G x y, w ∉ S ∧ É w S ∈ G) → u ≠ v → u ∉ P → v ∉ P →
      É u P ∈ 𝓡 → É v P ∈ 𝓡 →
      É w (É a (É b P)) ∈ 𝕦 t G u v ∧ ∃ β ∈ 𝕦 t G x y, P ⊆ β := by
    intro w u v P hw j E D hu hv
    have ⟨β, A, l, X, O⟩ := g _ hu
    have ⟨S2, Μ, H, W, N⟩ := g _ hv
    refine ⟨æõ A Μ hw l H X O W N j E D, β, A, ?_⟩
    rw [l]
    exact (subset_insert u P).trans ((subset_insert _ _).trans (subset_insert _ _))
  have f : C ⊆ univ.offDiag.filter (fun p : Ç n × Ç n ↦ a ∈ Rt p) ∪
      univ.offDiag.filter (fun p : Ç n × Ç n ↦ b ∈ Rt p) := by
    intro p hp
    rw [k, Ø] at hp
    have ⟨Γ, P, Q, hPQ, E, D, Α, υ, h1, h2, h3, h4⟩ := hp
    have j : p.1 ≠ p.2 := (Ă.1 Γ).2.2
    have τ : ∀ S ∈ 𝕦 t G x y, x ∉ S ∧ É x S ∈ G :=
      fun S e ↦ ⟨(Ű.1 e).2.1, (Ű.1 e).2.2.2.1⟩
    have σ : ∀ S ∈ 𝕦 t G x y, y ∉ S ∧ É y S ∈ G :=
      fun S e ↦ ⟨(Ű.1 e).2.2.1, (Ű.1 e).2.2.2.2⟩
    have ⟨΢, β, A, hP1⟩ := r x p.1 p.2 P τ j E D h1 h2
    have ⟨Ρ, S3, Λ, hQ1⟩ := r y p.1 p.2 Q σ j Α υ h3 h4
    have Τ : y ∉ β := (Ű.1 A).2.2.1
    have Χ : x ∉ S3 := (Ű.1 Λ).2.1
    have ⟨z, γ⟩ := 𝓔 (ν p j _ ΢) (ν p j _ Ρ)
    have ⟨J, ς, hzR⟩ := γ
    have I : z = a ∨ z = b := by
      rw [ñ, ñ, ñ] at J ς
      rcases J with rfl | rfl | rfl | hzP
      · grind
      · simp
      · simp
      · grind
    rw [Ć, Ø, Ø]
    rcases I with rfl | rfl
    · grind
    · grind
  have δ : #C ≤ ἁ Rt a + ἁ Rt b :=
    (Ú f).trans (Ā _ _)
  have h2 : 2 * (t - 3) * n = 2 * ((t - 3) * n) := by ring
  unfold 𝒪
  simp
  omega
end

lemma åâ {t U B q J : ℕ} {F G : Ð n}
    (d : Fin n × Fin n → Ñ n) (μ : ∀ p, #(d p) ≤ 3)
    (ν : ∀ p : Fin n × Fin n, p.1 ≠ p.2 → ∀ S ∈ 𝕦 t G p.1 p.2, #(d p) < 2 * #(S ∩ d p))
    (ht : 4 ≤ t) (hn : 0 < n) (Τ : ∀ E ∈ G, #E = t)
    (hP : #F + U * âæ t G ≤ #G + B)
    (w : ∀ o ⊆ G, #F + U * âæ t o ≤ #o + B → #G ≤ #o)
    (Ο : q * n ^ (t - 4) ≤ U) (Δ : 2 * (t - 3) * n ≤ q ^ 2)
    (hJ : n ^ (t - 3) < U * (J + 1)) (x : Fin n) :
    #(univ.filter (fun y ↦ x ≠ y ∧ ¬ 𝕎 (𝕦 t G x y))) ≤ #(𝒪 d q ×ˢ 𝒪 d q) * J := by
  set H := 𝒪 d q
  set Y := univ.filter (fun y ↦ x ≠ y ∧ ¬ 𝕎 (𝕦 t G x y)) with hY
  have C : ∀ y ∈ Y, ∃ m ∈ H ×ˢ H, m.1 ≠ m.2 ∧ m.1 ∈ d (x, y) ∧ m.2 ∈ d (x, y) := by
    intro y l
    simp [hY] at l
    have v := Ἅ l.2 (μ _) (ν (x, y) l.1)
    have ⟨a, b, c, i, α, W, hR⟩ := card_eq_three.1 v
    have L : a ∈ d (x, y) := by grind
    have K : b ∈ d (x, y) := by grind
    have A : c ∈ d (x, y) := by grind
    have R := fun {a b} L K i ↦
      æá (F := F) (U := U) (B := B) d μ ν ht hn hP w Ο Δ l.1 l.2
        (a := a) (b := b) L K i
    by_cases u : a ∈ H
    · rcases R K A W with h | h
      · exact ⟨(a, b), í.2 ⟨u, h⟩, i, L, K⟩
      · exact ⟨(a, c), í.2 ⟨u, h⟩, α, L, A⟩
    · have Ν := (R L K i).resolve_left u
      exact ⟨(b, c), í.2 ⟨Ν, ((R L A α).resolve_left u)⟩, W, K, A⟩
  choose! f Κ using C
  by_contra! T
  have ⟨m, i, hfib⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun y l ↦ (Κ y l).1) T
  set D := {y ∈ Y | f y = m} with hYab
  obtain ⟨I, N⟩ : D.Nonempty := by rw [← î]; omega
  have M := (Ø.1 N).1
  have V : f I = m := (Ø.1 N).2
  obtain ⟨-, e, β, X⟩ := Κ I M
  rw [V] at e β X
  set a := m.1
  set b := m.2
  have g : x ≠ I ∧ ¬ 𝕎 (𝕦 t G x I) := by grind
  have P := ãô d g.2 (Ἅ g.2 (μ _) (ν (x, I) g.1)) (ν (x, I) g.1)
  have Γ : x ≠ a := fun h ↦ P (h ▸ β)
  have Α : x ≠ b := fun h ↦ P (h ▸ X)
  set o := {E ∈ G | ¬ ({x, a, b} ⊆ E)} with hG'
  have k : o ⊆ G := Ě _ _
  have Λ : #G ≤ #o + n ^ (t - 3) := by
    have h1 : #G ≤ #o + #{E ∈ G | {x, a, b} ⊆ E} := by
      calc #G ≤ #(o ∪ {E ∈ G | {x, a, b} ⊆ E}) := by
            apply Ú
            intro E τ
            by_cases h : {x, a, b} ⊆ E
            · grind
            · grind
        _ ≤ _ := Ā _ _
    have h2 : #{E ∈ G | {x, a, b} ⊆ E} ≤ n ^ (t - 3) := by
      have := 𝒨 t ({x, a, b} : Ñ n)
      rw [ἓ Γ Α e] at this
      refine ī (Ú ?_) this
      intro E τ
      rw [Ø] at τ ⊢
      exact ⟨Ü.2 ⟨ò _, Τ E τ.1⟩, τ.2⟩
    omega
  set Q := D.image (fun y ↦ (x, y)) with hQ
  have σ : #Q = #D := Ĉ _ (fun y y' h ↦ by
    simpa using h)
  have ΢ : âæ t o + #Q ≤ âæ t G := by
    apply ãæ k
    intro p R
    obtain ⟨y, l, rfl⟩ := à.1 R
    have υ : y ∈ Y := (Ø.1 l).1
    have Ι : f y = m := (Ø.1 l).2
    have r : x ≠ y ∧ ¬ 𝕎 (𝕦 t G x y) := by grind
    refine ⟨r.1, r.2, ?_⟩
    obtain ⟨-, ς, γ, Z⟩ := Κ y υ
    rw [Ι] at γ Z
    have δ := ν (x, y) r.1
    have v := Ἅ r.2 (μ _) δ
    obtain ⟨c, A⟩ : (((d (x, y)).erase a).erase b).Nonempty := by
      rw [← î, ì (ÿ.2 ⟨e.symm, Z⟩),
        ì γ, v]
      norm_num
    have hcb : c ≠ b := (ÿ.1 A).1
    have hca : c ≠ a := (ÿ.1 (ô A)).1
    have hcR : c ∈ d (x, y) := ô (ô A)
    have ε : d (x, y) = {a, b, c} := by
      symm
      apply ç
      · grind
      · grind
    refine ⟨c, fun S hS ↦ ?_⟩
    have Ρ : S ∈ 𝕦 t G x y := 𝓨 k x y hS
    by_contra Μ
    have ⟨haS, hbS⟩ := 𝓎 ε (𝒶 v (δ S Ρ)) Μ
    have O : É x S ∈ o := (Ű.1 hS).2.2.2.1
    apply (Ø.1 O).2
    intro z Χ
    simp at Χ
    rcases Χ with rfl | rfl | rfl
    · simp
    · grind
    · grind
  apply 𝕓 hP w k (j := #Q) (by omega) ΢
  have : U * (J + 1) ≤ U * #Q := Û _ (by omega)
  omega
lemma èë {t U B q J Υ : ℕ} (z : 4 ≤ t) (H : 0 < n)
    (F : Ð n) (O : Ö F t) (X : ¬ Õ F)
    (β : n * n * U ≤ B)
    (K : (t - 1) ^ 3 * n ^ (t - 4) < U) (I : q * n ^ (t - 4) ≤ U)
    (A : 2 * (t - 3) * n ≤ q ^ 2) (V : n ^ (t - 3) < U * (J + 1))
    (W : ∀ h : ℕ, h * q ^ 2 ≤ 12 * (n * n) → h ≤ Υ) :
    ∃ G ⊆ F, (∀ x y : Fin n, x ≠ y → 𝕎 (𝕦 t G x y)) ∧
      #F ≤ #G + B + n * (Υ * Υ * J) * (3 * n ^ (t - 3)) := by
  set S := F.powerset.filter (fun G ↦ #F + U * âæ t G ≤ #G + B) with m
  have P : F ∈ S := by
    rw [m, Ø]
    refine ⟨mem_powerset_self F, ?_⟩
    have := Û U (èå t F)
    have : U * (n * n) = n * n * U := by ring
    omega
  obtain ⟨G, u, N⟩ := exists_min_image S card ⟨F, P⟩
  rw [m, Ø, mem_powerset] at u
  obtain ⟨i, T⟩ := u
  have g : ∀ G' ⊆ G, #F + U * âæ t G' ≤ #G' + B → #G ≤ #G' := by grind
  have M : ∀ E ∈ G, #E = t := fun E Y ↦ O E (i Y)
  choose Q μ ν using æó (t := t) z H X i T g K
  have o := ν
  have r : #(𝒪 Q q) ≤ Υ := W _ (æâ Q μ)
  have l : ∀ x : Ç n, #(univ.filter (fun y ↦ x ≠ y ∧ ¬ 𝕎 (𝕦 t G x y))) ≤
      Υ * Υ * J := by
    intro x
    refine (åâ Q μ o z H M T g I A V x).trans ?_
    rw [Đ]
    exact Ù _ (Ĝ r r)
  set c := univ.offDiag.filter (fun p : Ç n × Ç n ↦ ¬ 𝕎 (𝕦 t G p.1 p.2)) with b
  have a : #c ≤ n * (Υ * Υ * J) := by
    rw [ĥ (f := Prod.fst) (t := Ê) (fun p _ ↦ Ý _)]
    calc ∑ x ∈ Ê, #{p ∈ c | p.1 = x}
        ≤ ∑ _x ∈ (Ê : Ñ n), Υ * Υ * J := by
          apply â
          intro x _
          refine ī ?_ (l x)
          apply å Prod.snd
          · intro p d
            simp [b] at d ⊢
            obtain ⟨⟨D, C⟩, rfl⟩ := d
            exact ⟨D, C⟩
          · intro p d α k h
            simp [b] at d k
            exact Prod.ext (d.2.trans k.2.symm) h
      _ = n * (Υ * Υ * J) := by simp
  set e := c.biUnion (fun p ↦ (𝕦 t G p.1 p.2).image (É p.1)) with v
  have j : #e ≤ n * (Υ * Υ * J) * (3 * n ^ (t - 3)) := by
    calc #e ≤ ∑ p ∈ c, #((𝕦 t G p.1 p.2).image (É p.1)) := é
      _ ≤ ∑ _p ∈ c, 3 * n ^ (t - 3) := by
          apply â
          intro p d
          simp [b] at d
          refine ċ.trans ?_
          exact ææ z (Ἅ d.2 (μ p) (ν p d.1)) (ν p d.1)
      _ = #c * (3 * n ^ (t - 3)) := by simp
      _ ≤ _ := Ù _ a
  refine ⟨G \ e, ð.trans i, ?_, ?_⟩
  · intro x y w
    by_cases R : 𝕎 (𝕦 t G x y)
    · exact âç (𝓨 ð x y) R
    · refine ⟨⟨0, H⟩, fun S m ↦ ?_⟩
      exfalso
      have L := 𝓨 ð x y m
      have Z : É x S ∈ G \ e := (Ű.1 m).2.2.2.1
      apply (æ.1 Z).2
      rw [v, ë]
      refine ⟨(x, y), ?_, à.2 ⟨S, L, rfl⟩⟩
      simp [b]
      exact ⟨w, R⟩
  · grind
lemma 𝔙 {n k : ℕ} (d : 0 < n) (c : 2 * k ≤ n) :
    n ^ k ≤ 2 ^ k * k.factorial * (n - 1).choose k := by
  have a : n ≤ 2 * (n - k) := by omega
  have b : (n - k) ^ k ≤ (n - 1).descFactorial k := by
    simpa [ň (show 1 ≤ n by omega)] using
      (n - 1).pow_sub_le_descFactorial k
  calc
    n ^ k ≤ (2 * (n - k)) ^ k := û a k
    _ = 2 ^ k * (n - k) ^ k := ı _ _ _
    _ ≤ 2 ^ k * (n - 1).descFactorial k := Û _ b
    _ = _ := by rw [Ĥ, ħ]
end

lemma åô : êà := by
  intro t V ε Q
  let C := 2 ^ (t - 1) * (t - 1).factorial
  let L := ⌈2 * (C : ℝ) / ε⌉₊ + 1
  have Z : 2 * (C : ℝ) ≤ ε * L := by
    have := (ĭ Q).1 (Nat.le_ceil (2 * (C : ℝ) / ε)); push_cast [L]; linarith
  let Υ := 48 * L ^ 2; let J := 2 * L; let K := Υ * Υ * J
  let z := (t - 1) ^ 3 + 4 * L * (t - 3) + 1; let P := ⌈6 * (K : ℝ) * C / ε⌉₊
  rw [Filter.eventually_atTop]
  refine ⟨L * z + 2 * (t - 1) + 2 * L + P + 1, fun n υ F w R ↦ ?_⟩
  have i : 0 < n := by omega
  have f : 0 < L := by omega
  let q := n / L
  have g : z ≤ q := (ľ f).2 (by nlinarith)
  have H : 1 ≤ q := by dsimp [z] at g; omega
  have m : n ≤ 2 * L * q := by have O := Nat.div_add_mod n L; have Δ := Nat.mod_lt n f; dsimp [q] at H ⊢; nlinarith
  let U := q * n ^ (t - 4); let B := n * n * U
  have r : 0 < n ^ (t - 4) := ł i _
  have M : (t - 1) ^ 3 * n ^ (t - 4) < U := Nat.mul_lt_mul_of_pos_right (by dsimp [z] at g; omega) r
  have D : 2 * (t - 3) * n ≤ q ^ 2 := by
    have : 4 * L * (t - 3) ≤ q := by dsimp [z] at g; omega
    nlinarith [Û (2 * (t - 3)) m]
  have β : n ^ (t - 3) < U * (J + 1) := by
    rw [show n ^ (t - 3) = n * n ^ (t - 4) by rw [← pow_succ']; congr 1; omega]
    have O : n < q * (J + 1) := by dsimp [J]; nlinarith
    have := Nat.mul_lt_mul_of_pos_right O r
    dsimp [U]; nlinarith
  have γ : ∀ h : ℕ, h * q ^ 2 ≤ 12 * (n * n) → h ≤ Υ := fun h W ↦
    ğ (W.trans (by dsimp [Υ]; nlinarith [Ĝ m m])) (by positivity)
  have ⟨G, p, l, o⟩ := èë (J := J) (Υ := Υ) V i F w R le_rfl M le_rfl D β γ
  refine ⟨G, p, fun E δ ↦ w E (p δ), fun h ↦ R (àð p h), ?_,
    fun x y A ↦ let ⟨v, hv⟩ := l x y A; ⟨v, fun S a b c d e ↦ hv S (Ű.2 ⟨a, b, c, d, e⟩)⟩⟩
  let s := (n - 1).choose (t - 1); let X := n * K * (3 * n ^ (t - 3))
  have j : n ^ (t - 1) ≤ C * s := 𝔙 (k := t - 1) i (by omega)
  have N : L * B ≤ C * s := ī (by
    rw [show n ^ (t - 1) = n * n * n * n ^ (t - 4) by rw [show t - 1 = (t - 4) + 3 by omega, pow_add]; ring]
    have α : L * q ≤ n := Nat.mul_div_le n L
    have : L * B = n * n * (L * q) * n ^ (t - 4) := by dsimp [B, U]; ring
    rw [this]; gcongr) j
  have I : n * X ≤ 3 * K * (C * s) := ī (by
    rw [show n ^ (t - 1) = n * n * n ^ (t - 3) by rw [show t - 1 = (t - 3) + 2 by omega, pow_add]; ring]
    dsimp [X]; ring_nf; exact le_rfl) (Û (3 * K) j)
  have T : 6 * (K : ℝ) * C ≤ ε * n := by
    have u : (P : ℝ) ≤ n := by exact_mod_cast (show P ≤ n by omega)
    have := (ĭ Q).1 ((Nat.le_ceil (6 * (K : ℝ) * C / ε)).trans u)
    linarith
  have O : (#F : ℝ) ≤ #G + B + X := by exact_mod_cast o
  have Γ : (L : ℝ) * B ≤ C * s := by exact_mod_cast N
  have Α : (n : ℝ) * X ≤ 3 * K * (C * s) := by exact_mod_cast I
  have τ : (0 : ℝ) < L := by exact_mod_cast f
  have σ : (0 : ℝ) < n := by exact_mod_cast i
  have ς : 2 * (B : ℝ) ≤ ε * s := le_of_mul_le_mul_left (by nlinarith [show (0 : ℝ) ≤ s by positivity]) τ
  have Y : 2 * (X : ℝ) ≤ ε * s := le_of_mul_le_mul_left (by nlinarith [show (0 : ℝ) ≤ s by positivity]) σ
  linarith
end

section

section

variable {X Y : Type*} [Â X] [Â Y] [Ã X] [Ã Y]

section

variable (H : À (X × Y))

def çè (x : X) : À Y := univ.filter (fun y ↦ (x, y) ∈ H)
def åç (y : Y) : À X := univ.filter (fun x ↦ (x, y) ∈ H)
def 𝓁 (x x' : X) : ℕ := #(çè H x ∩ çè H x')
def èð (y y' : Y) : ℕ := #(åç H y ∩ åç H y')

omit [Â X] in
@[simp] lemma 𝔆 {x : X} {y : Y} : y ∈ çè H x ↔ (x, y) ∈ H := by simp [çè]
omit [Â Y] in
@[simp] lemma âå {x : X} {y : Y} : x ∈ åç H y ↔ (x, y) ∈ H := by simp [åç]

omit [Â X] in
lemma 𝓀 (x a : X) : 𝓁 H x a = 𝓁 H a x := by simp [𝓁, Ņ]
variable (ρ : X → X → Prop)

def èô (Ξ : À (Á X)) (Ζ : À (Á Y)) : Prop :=
  (∀ a b : X, a ≠ b → 2 ≤ 𝓁 H a b → s(a, b) ∉ Ξ → ρ a b) ∧
  (∀ c d : Y, c ≠ d → 2 ≤ èð H c d → s(c, d) ∉ Ζ →
    ∀ a ∈ åç H c ∩ åç H d, ∀ b ∈ åç H c ∩ åç H d, a ≠ b → ρ a b)

def 𝕄 : À (X × X × X) :=
  univ.filter (fun p : X × X × X ↦ p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2 ∧
    2 ≤ 𝓁 H p.1 p.2.1 ∧ 2 ≤ 𝓁 H p.2.1 p.2.2 ∧ ρ p.1 p.2.1 ∧ ρ p.2.1 p.2.2 ∧
    (çè H p.1 ∩ çè H p.2.1 ∩ çè H p.2.2).Nonempty)

end

omit [Â X] in
lemma 𝓦 {H a : À (X × Y)} (h : a ⊆ H) (x : X) : çè a x ⊆ çè H x := by grind [çè, 𝔆]
omit [Â Y] in
lemma àó {H a : À (X × Y)} (h : a ⊆ H) (y : Y) : åç a y ⊆ åç H y := by grind [åç, âå]
omit [Â X] in
lemma 𝒿 {H b : À (X × Y)} (h : b ⊆ H) (x a : X) : 𝓁 b x a ≤ 𝓁 H x a :=
  Ú (Ğ (𝓦 h x) (𝓦 h a))
omit [Â Y] in
lemma èà {H b : À (X × Y)} (h : b ⊆ H) (y a : Y) : èð b y a ≤ èð H y a :=
  Ú (Ğ (àó h y) (àó h a))
lemma ãä {ρ : X → X → Prop} {H b : À (X × Y)} (h : b ⊆ H) :
    𝕄 b ρ ⊆ 𝕄 H ρ := by
  intro p a
  simp only [𝕄, Ø, Ý, ä] at a ⊢
  have ⟨l, k, j, i, g, f, e, d⟩ := a
  refine ⟨l, k, j, i.trans (𝒿 h _ _), g.trans (𝒿 h _ _), f, e, ?_⟩
  have ⟨w, c⟩ := d
  exact ⟨w, Ğ (Ğ (𝓦 h _) (𝓦 h _))
    (𝓦 h _) c⟩
lemma 𝓣 {α : Type*} [Ã α] {s : À α} (d : 2 ≤ #s) (a : α) :
    ∃ b ∈ s, b ≠ a := by
  by_contra! h
  have : s ⊆ {a} := fun b c ↦ ê.2 (h b c)
  have := Ú this
  simp at this
  omega
lemma 𝕆 {α : Type*} [Ã α] {s : À α} {a b : α} (f : a ∈ s)
    (e : b ∈ s) (c : a ≠ b) : 2 ≤ #s := by
  have : ({a, b} : À α) ⊆ s := by grind
  have d := Ú this
  rw [card_pair c] at d
  exact d
section

variable {ρ : X → X → Prop} (ω : ∀ a b, ρ a b → ρ b a)
  {H : À (X × Y)} {Ξ : À (Á X)} {Ζ : À (Á Y)}
  (ζ : èô H ρ Ξ Ζ)
  {x x' : X} {y : Y} (hxx' : x ≠ x') (hP : s(x, x') ∈ Ξ) (hxy : (x, y) ∈ H)
  (hx'y : (x', y) ∈ H)

open scoped Classical

def ãë (Ξ : À (Á X)) (H : À (X × Y)) (x : X) (y : Y) : À X :=
  univ.filter (fun u ↦ u ≠ x ∧ s(x, u) ∈ Ξ ∧ (u, y) ∈ H)
def äò (Ξ : À (Á X)) (H : À (X × Y)) (x : X) (y : Y) : À X :=
  univ.filter (fun u ↦ u ≠ x ∧ s(x, u) ∉ Ξ ∧ 2 ≤ 𝓁 H x u ∧ (u, y) ∈ H)
def æò (Ζ : À (Á Y)) (H : À (X × Y)) (x : X) (y : Y) : À Y :=
  univ.filter (fun v ↦ v ≠ y ∧ s(y, v) ∈ Ζ ∧ (x, v) ∈ H)
def éå (Ζ : À (Á Y)) (H : À (X × Y)) (x : X) (y : Y) : À Y :=
  univ.filter (fun v ↦ v ≠ y ∧ s(y, v) ∉ Ζ ∧ 2 ≤ èð H y v ∧ (x, v) ∈ H)
def 𝔕 (ρ : X → X → Prop) (Ξ : À (Á X)) (H : À (X × Y))
    (x : X) (y : Y) : À X :=
  (äò Ξ H x y).filter (fun u ↦ ∃ u₂ ∈ äò Ξ H x y, u₂ ≠ u ∧ ¬ ρ u u₂)
def éë (ρ : X → X → Prop) (Ξ : À (Á X)) (H : À (X × Y))
    (x : X) (y : Y) : À (X × X × X) :=
  ((äò Ξ H x y ×ˢ äò Ξ H x y).filter (fun p ↦ p.1 ≠ p.2 ∧ ¬ ρ p.1 p.2)).image
    (fun p ↦ (p.1, x, p.2))
def âè (ρ : X → X → Prop) (Ξ : À (Á X)) (Ζ : À (Á Y))
    (H : À (X × Y)) (x : X) (y : Y) : À (X × Y) :=
  (æò Ζ H x y).image (fun v ↦ (x, v)) ∪
    (ãë Ξ H x y ∪ 𝔕 ρ Ξ H x y).image (fun u ↦ (u, y))
def âé (Ξ : À (Á X)) (H : À (X × Y)) (x : X) (y : Y) :
    À (Á X) :=
  Ξ \ (ãë Ξ H x y).image (fun u ↦ s(x, u))
def çð (Ζ : À (Á Y)) (H : À (X × Y)) (x : X) (y : Y) :
    À (Á Y) :=
  Ζ \ (æò Ζ H x y).image (fun v ↦ s(y, v))

lemma çå {a : X} {b : Y} :
    (a, b) ∈ âè ρ Ξ Ζ H x y ↔ (a = x ∧ b ∈ æò Ζ H x y) ∨
      (b = y ∧ (a ∈ ãë Ξ H x y ∨ a ∈ 𝔕 ρ Ξ H x y)) := by simp [âè, æò, ãë, 𝔕]; grind
lemma 𝕉 {a : X} {b : Y} :
    (a, b) ∈ H \ âè ρ Ξ Ζ H x y ↔ (a, b) ∈ H ∧ ¬ (a = x ∧ b ∈ æò Ζ H x y) ∧
      ¬ (b = y ∧ a ∈ ãë Ξ H x y ∪ 𝔕 ρ Ξ H x y) := by
  rw [æ, çå, Ć]
  tauto

lemma èî {u : X} (g : u ≠ x) (f : (u, y) ∈ H) (e : (x, y) ∈ H) {w : Y}
    (c : (x, w) ∈ H) (h : (u, w) ∈ H) (d : w ≠ y) :
    w ∈ æò Ζ H x y ∨ w ∈ éå Ζ H x y := by
  have j : 2 ≤ èð H y w :=
    𝕆 (a := x) (b := u) (by simp [e, c]) (by simp [f, h]) g.symm
  by_cases i : s(y, w) ∈ Ζ
  · left; simp [æò, d, i, c]
  · right; simp [éå, d, i, j, c]
lemma éó {v : Y} (h : v ≠ y) (g : (x, v) ∈ H) (f : (x, y) ∈ H) {z : X}
    (c : (z, y) ∈ H) (e : (z, v) ∈ H) (d : z ≠ x) :
    z ∈ ãë Ξ H x y ∨ z ∈ äò Ξ H x y := by
  have j : 2 ≤ 𝓁 H x z :=
    𝕆 (a := y) (b := v) (by simp [f, c]) (by simp [g, e]) h.symm
  by_cases i : s(x, z) ∈ Ξ
  · left; simp [ãë, d, i, c]
  · right; simp [äò, d, i, j, c]
include ζ in

lemma êã {w : Y} (c : w ∈ éå Ζ H x y) {a b : X} (f : (a, y) ∈ H) (g : (a, w) ∈ H)
    (d : (b, y) ∈ H) (e : (b, w) ∈ H) (h : a ≠ b) : ρ a b := by
  simp only [éå, Ø, Ý, ä] at c
  exact ζ.2 y w c.1.symm c.2.2.1 c.2.1 a (by simp [f, g]) b (by simp [d, e]) h
include ζ in

lemma ãê {u : X} (i : u ∈ ãë Ξ H x y) (b : (x, y) ∈ H) (e : ¬ ρ x u) :
    𝓁 (H \ âè ρ Ξ Ζ H x y) x u = 0 := by
  rw [𝓁, Ļ, eq_empty_iff_forall_notMem]
  intro w g
  simp only [ã, 𝔆, 𝕉] at g
  obtain ⟨⟨c, j, -⟩, ⟨huw, -, huU⟩⟩ := g
  have a := i
  simp only [ãë, Ø, Ý, ä] at a
  have d : w ≠ y := fun h ↦ huU ⟨h, Ą _ i⟩
  rcases èî (Ζ := Ζ) a.1 a.2.2 b c huw d with k | f
  · grind
  · exact e (êã ζ f b c a.2.2 huw a.1.symm)
include ζ ω in
lemma çï (j : (x, y) ∈ H) :
    èô (H \ âè ρ Ξ Ζ H x y) ρ (âé Ξ H x y) (çð Ζ H x y) := by
  constructor
  · intro a b g L f
    by_cases A : s(a, b) ∈ Ξ
    · 
      have : s(a, b) ∈ (ãë Ξ H x y).image (fun u ↦ s(x, u)) := by
        by_contra h; exact f (æ.2 ⟨A, h⟩)
      have ⟨u, U, o⟩ := à.1 this
      have e := U
      simp only [ãë, Ø, Ý, ä] at e
      have R : ρ x u := by
        have K : 2 ≤ 𝓁 (H \ âè ρ Ξ Ζ H x y) x u := by
          rcases ý.1 o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · rwa [𝓀]
        have ⟨w, N, E⟩ := 𝓣 K y
        simp only [ã, 𝔆, 𝕉] at N
        obtain ⟨⟨n, T, -⟩, ⟨huw, -, -⟩⟩ := N
        rcases èî (Ζ := Ζ) e.1 e.2.2 j n huw E with V | J
        · grind
        · exact êã ζ J j n e.2.2 huw e.1.symm
      rcases ý.1 o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · grind
    · exact ζ.1 a b g (L.trans (𝒿 ð _ _)) A
  · intro c d I L f a Q b P g
    by_cases t : s(c, d) ∈ Ζ
    · have : s(c, d) ∈ (æò Ζ H x y).image (fun v ↦ s(y, v)) := by
        by_contra h; exact f (æ.2 ⟨t, h⟩)
      have ⟨v, O, F⟩ := à.1 this
      have k := O
      simp only [æò, Ø, Ý, ä] at k
      
      have p : ∀ z ∈ åç (H \ âè ρ Ξ Ζ H x y) c ∩ åç (H \ âè ρ Ξ Ζ H x y) d,
          z ∈ äò Ξ H x y ∧ z ∉ 𝔕 ρ Ξ H x y := by
        intro z S
        have m : (z, y) ∈ H \ âè ρ Ξ Ζ H x y ∧ (z, v) ∈ H \ âè ρ Ξ Ζ H x y := by
          simp only [ã, âå] at S
          rcases ý.1 F with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · grind
        rw [𝕉, 𝕉] at m
        obtain ⟨⟨B, -, D⟩, ⟨hzv, hzV, -⟩⟩ := m
        have C : z ≠ x := fun h ↦ hzV ⟨h, O⟩
        have M : z ∉ ãë Ξ H x y ∪ 𝔕 ρ Ξ H x y := fun h ↦ D ⟨rfl, h⟩
        rcases éó (Ξ := Ξ) k.1 k.2.2 j B hzv C with h | h
        · grind
        · grind
      have ⟨r, l⟩ := p a Q
      obtain ⟨q, -⟩ := p b P
      by_contra G
      exact l (Ø.2 ⟨r, b, q, g.symm, G⟩)
    · have i : åç (H \ âè ρ Ξ Ζ H x y) c ∩ åç (H \ âè ρ Ξ Ζ H x y) d ⊆
          åç H c ∩ åç H d := Ğ (àó ð _) (àó ð _)
      exact ζ.2 c d I (L.trans (èà ð _ _)) t a (i Q) b (i P) g
include ζ ω in
lemma éä (d : (x, y) ∈ H) :
    #(éë ρ Ξ H x y) + #(𝕄 (H \ âè ρ Ξ Ζ H x y) ρ) ≤ #(𝕄 H ρ) := by
  rw [← ø]
  · apply Ú
    apply ŉ _ (ãä ð)
    intro p g
    obtain ⟨⟨u₁, u₂⟩, Ε, rfl⟩ := à.1 g
    simp only [Ø, í] at Ε
    obtain ⟨⟨a, b⟩, hne, hnc⟩ := Ε
    simp only [äò, Ø, Ý, ä] at a b
    simp only [𝕄, Ø, Ý, ä]
    refine ⟨a.1, b.1.symm, hne, by rw [𝓀]; exact a.2.2.1, b.2.2.1,
      ω _ _ (ζ.1 x u₁ a.1.symm a.2.2.1 a.2.1), ζ.1 x u₂ b.1.symm b.2.2.1 b.2.1,
      ⟨y, by simp [a.2.2.2, d, b.2.2.2]⟩⟩
  · rw [á]
    intro p g e
    obtain ⟨⟨u₁, u₂⟩, Ε, rfl⟩ := à.1 g
    simp only [Ø, í] at Ε
    obtain ⟨⟨a, b⟩, hne, hnc⟩ := Ε
    have c₁'' : u₁ ∈ 𝔕 ρ Ξ H x y := Ø.2 ⟨a, u₂, b, hne.symm, hnc⟩
    simp only [äò, Ø, Ý, ä] at a b
    simp only [𝕄, Ø, Ý, ä] at e
    have ⟨w, j⟩ := e.2.2.2.2.2.2.2
    simp only [ã, 𝔆, 𝕉] at j
    obtain ⟨⟨⟨c₁w, -, c₁U⟩, ⟨hxw, hxV, -⟩⟩, ⟨c₂w, -, -⟩⟩ := j
    have f : w ≠ y := fun h ↦ c₁U ⟨h, ą _ c₁''⟩
    rcases èî (Ζ := Ζ) a.1 a.2.2.2 d hxw c₁w f with k | i
    · grind
    · exact hnc (êã ζ i a.2.2.2 c₁w b.2.2.2 c₂w hne)
lemma æñ :
    #(âè ρ Ξ Ζ H x y) + #(âé Ξ H x y) + #(çð Ζ H x y) ≤ #Ξ + #Ζ + #(éë ρ Ξ H x y) := by
  have o : #(âè ρ Ξ Ζ H x y) ≤ #(æò Ζ H x y) + #(ãë Ξ H x y) + #(𝔕 ρ Ξ H x y) := by grind [âè, æò, ãë, 𝔕]
  have i : #(𝔕 ρ Ξ H x y) ≤ #(éë ρ Ξ H x y) := by
    calc _ ≤ #((éë ρ Ξ H x y).image (fun p ↦ p.1)) := by
          apply Ú
          intro u c
          have ⟨d, u₂, c₂, f, g⟩ := Ø.1 c
          exact à.2 ⟨(u, x, u₂), à.2 ⟨(u, u₂), by
            simp; exact ⟨⟨d, c₂⟩, f.symm, g⟩, rfl⟩, rfl⟩
      _ ≤ _ := ċ
  have l : #(âé Ξ H x y) + #(ãë Ξ H x y) = #Ξ := by
    have a : (ãë Ξ H x y).image (fun u ↦ s(x, u)) ⊆ Ξ := by
      intro p e
      obtain ⟨u, c, rfl⟩ := à.1 e
      exact (Ø.1 c).2.2.1
    have b : #((ãë Ξ H x y).image (fun u ↦ s(x, u))) = #(ãë Ξ H x y) :=
      Ĉ _ (fun u n h ↦ by
        simpa using (Ħ.1 h))
    rw [âé, ù a, b]
    have := Ú a
    omega
  have k : #(çð Ζ H x y) + #(æò Ζ H x y) = #Ζ := by
    have a : (æò Ζ H x y).image (fun v ↦ s(y, v)) ⊆ Ζ := by
      intro p e
      obtain ⟨v, j, rfl⟩ := à.1 e
      exact (Ø.1 j).2.2.1
    have b : #((æò Ζ H x y).image (fun v ↦ s(y, v))) = #(æò Ζ H x y) :=
      Ĉ _ (fun v m h ↦ by
        simpa using (Ħ.1 h))
    rw [çð, ù a, b]
    have := Ú a
    omega
  omega
lemma äí (_hxy : (x, y) ∈ H) : âè ρ Ξ Ζ H x y ⊆ H := by
  intro e b
  simp [âè] at b
  rcases b with ⟨v, c, rfl⟩ | ⟨u, a, rfl⟩
  · exact (Ø.1 c).2.2.2
  · rcases a with a | a
    · exact (Ø.1 a).2.2.2
    · exact (Ø.1 (Ø.1 a).1).2.2.2.2
omit [Â Y] in
lemma èê (a : x ≠ x') (c : s(x, x') ∈ Ξ) (b : (x', y) ∈ H) :
    #(âé Ξ H x y) < #Ξ := by grind [âé, ãë]
omit [Â Y] in
lemma ãé {a b : X} (d : s(a, b) ∈ Ξ) (c : s(a, b) ∉ âé Ξ H x y) :
    ∃ u ∈ ãë Ξ H x y, s(a, b) = s(x, u) := by grind [âé, ãë]
end

lemma áõ {ρ : X → X → Prop} (ω : ∀ a b, ρ a b → ρ b a) :
    ∀ (k : ℕ) (H : À (X × Y)) (Ξ : À (Á X)) (Ζ : À (Á Y)), #Ξ ≤ k → èô H ρ Ξ Ζ →
      ∃ R ⊆ H, #R ≤ #Ξ + #Ζ + #(𝕄 H ρ) ∧
        ∀ a b : X, s(a, b) ∈ Ξ → a ≠ b → ¬ ρ a b → 𝓁 (H \ R) a b = 0 := by
  intro k
  induction k with
  | zero =>
    intro H Ξ Ζ Η _
    refine ⟨∅, empty_subset _, by simp, ?_⟩
    intro a b c
    rw [Ļ.1 (Nat.le_zero.1 Η)] at c
    simp at c
  | succ k ih =>
    intro H Ξ Ζ Η ζ
    by_cases i : ∃ x e : X, s(x, e) ∈ Ξ ∧ x ≠ e ∧ ¬ ρ x e
    swap
    · push Not at i
      refine ⟨∅, empty_subset _, by simp, ?_⟩
      intro a b c f v
      exact absurd (i a b c f) v
    have ⟨x, e, G, o, v⟩ := i
    by_cases w : 𝓁 H x e = 0
    · 
      set m := Ξ.erase s(x, e)
      have A : #m < #Ξ := card_erase_lt_of_mem G
      have l : èô H ρ m Ζ := by
        refine ⟨fun a b c D r ↦ ?_, ζ.2⟩
        by_cases n : s(a, b) = s(x, e)
        · exfalso
          rcases ý.1 n with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · rw [𝓀] at D; omega
        · exact ζ.1 a b c D (fun h ↦ r (ÿ.2 ⟨n, h⟩))
      have ⟨R, j, C, J⟩ := ih H m Ζ (by omega) l
      refine ⟨R, j, by omega, ?_⟩
      intro a b c f t
      by_cases n : s(a, b) = s(x, e)
      · have Υ : 𝓁 H a b = 0 := by
          rcases ý.1 n with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · rw [𝓀]; exact w
        exact Nat.eq_zero_of_le_zero (Υ ▸ 𝒿 ð a b)
      · grind
    · 
      have ⟨y, F⟩ := î.1 (Nat.pos_of_ne_zero w)
      simp [𝔆] at F
      have ⟨d, p⟩ := F
      set z := H \ âè ρ Ξ Ζ H x y
      have A := èê (H := H) (y := y) o G p
      have ⟨R, j, C, J⟩ := ih z (âé Ξ H x y) (çð Ζ H x y) (by omega)
        (çï ω ζ d)
      refine ⟨âè ρ Ξ Ζ H x y ∪ R, ŉ (äí d)
        (j.trans ð), ?_, ?_⟩
      · have L : #(âè ρ Ξ Ζ H x y) + #(âé Ξ H x y) + #(çð Ζ H x y) ≤ #Ξ + #Ζ + #(éë ρ Ξ H x y) := æñ
        have D : #(éë ρ Ξ H x y) + #(𝕄 z ρ) ≤ #(𝕄 H ρ) :=
          éä ω ζ d
        have K := Ā (âè ρ Ξ Ζ H x y) R
        omega
      · intro a b c f t
        have q : H \ (âè ρ Ξ Ζ H x y ∪ R) = z \ R := by grind
        rw [q]
        by_cases B : s(a, b) ∈ âé Ξ H x y
        · grind
        · have ⟨u, I, n⟩ := ãé c B
          have g : ¬ ρ x u := by grind
          have Υ := ãê ζ I d g
          have E : 𝓁 z a b = 0 := by
            rcases ý.1 n with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · omega
            · rw [𝓀]; exact Υ
          exact Nat.eq_zero_of_le_zero (E ▸ 𝒿 ð a b)
end

section

variable {X : Type*} [Â X] [Ã X] {m : ℕ}

section

variable (F : Ó X m)

def Ş (e : Á (Fin m)) : À X := univ.filter (fun x ↦ (x, e) ∈ F)

def ŏ (x x' : X) : Ò m := univ.filter (fun e ↦ (x, e) ∈ F ∧ (x', e) ∈ F)

def ãç (y : Fin m) : À (X × Fin m) := univ.filter (fun p ↦ (p.1, s(y, p.2)) ∈ F)

@[simp] lemma ŗ {e : Á (Fin m)} {x : X} : x ∈ Ş F e ↔ (x, e) ∈ F := by simp [Ş]
omit [Â X] in
@[simp] lemma Ť {x a : X} {e : Á (Fin m)} :
    e ∈ ŏ F x a ↔ (x, e) ∈ F ∧ (a, e) ∈ F := by simp [ŏ]
@[simp] lemma àî {y : Fin m} {p : X × Fin m} : p ∈ ãç F y ↔ (p.1, s(y, p.2)) ∈ F := by
  simp [ãç]

omit [Â X] in
lemma 𝕈 (x a : X) : ŏ F x a = ŏ F a x := by aesop
def Ŧ (S : Ò m) : Prop := ∃ c, ∀ e ∈ S, c ∈ e

def Ŝ (a b c : Fin m) : Ò m := {s(a, b), s(b, c), s(a, c)}

def š (S : Ò m) : Prop := ∃ a b c : Fin m, a < b ∧ b < c ∧ S = Ŝ a b c

end

omit [Â X] in
lemma Ŵ {F b : Ó X m} (h : b ⊆ F) (x a : X) :
    ŏ b x a ⊆ ŏ F x a := by grind [ŏ, Ť]
lemma 𝒩 {F a : Ó X m} (h : a ⊆ F) (e : Á (Fin m)) :
    Ş a e ⊆ Ş F e := by grind [Ş, ŗ]
lemma èó {F a : Ó X m} (h : a ⊆ F) (y : Fin m) :
    ãç a y ⊆ ãç F y := by grind [ãç, àî]
lemma ἄ {a b c : Fin m} {e : Á (Fin m)} :
    e ∈ Ŝ a b c ↔ e = s(a, b) ∨ e = s(b, c) ∨ e = s(a, c) := by simp [Ŝ]

lemma 𝒵 {a b c f d e : Fin m} (o : a < b) (n : b < c) (l : f < d)
    (k : d < e) (h : Ŝ a b c = Ŝ f d e) : a = f ∧ b = d ∧ c = e := by
  have j : s(a, b) ∈ Ŝ f d e := h ▸ (by simp [Ŝ])
  have g : s(b, c) ∈ Ŝ f d e := h ▸ (by simp [Ŝ])
  have i : s(a, c) ∈ Ŝ f d e := h ▸ (by simp [Ŝ])
  simp [ἄ] at j g i
  omega
lemma ãî {a b c : Fin m} (e : a < b) (d : b < c) : ¬ Ŧ (Ŝ a b c) := by simp [Ŧ, Ŝ]; grind
lemma 𝕠 {S : Ò m} {y y₁ y₂ c : Fin m} (f : s(y, y₁) ∈ S)
    (d : s(y, y₂) ∈ S) (a : y₁ ≠ y₂) (b : ∀ e ∈ S, c ∈ e) : c = y := by grind
def çç (S : Ò m) (Υ : Fin m) : Fin m :=
  if h : š S then h.choose else if h' : Ŧ S then h'.choose else Υ

lemma çæ {S : Ò m} {a b c : Fin m} (j : a < b) (i : b < c)
    (h : S = Ŝ a b c) (Υ : Fin m) : çç S Υ = a := by

  have g : š S := ⟨a, b, c, j, i, h⟩
  rw [çç, dif_pos g]
  have ⟨l, k, f, e, d⟩ := g.choose_spec
  exact (𝒵 f e j i (d.symm.trans h)).1
lemma æä {S : Ò m} (b : Ŧ S) (a : ¬ š S) (Υ : Fin m) :
    ∀ e ∈ S, çç S Υ ∈ e := by grind [Ŧ, š, çç]
section

variable (ρ : X → X → Prop)

def 𝕘 (F : Ó X m) (u v : Fin m) : Prop :=
  ∃ y, 2 ≤ #(Ş F s(u, y) ∩ Ş F s(v, y))

def Œ (A : À X) : Prop := ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ρ a b

def æí (F : Ó X m) (q : Á (Fin m)) (w : Fin m) : Prop :=
  ∀ u v y : Fin m, q = s(u, v) → y ≠ u → y ≠ v → y ≠ w →
    Œ ρ (Ş F s(u, y) ∩ Ş F s(v, y))

def éð (F : Ó X m) (q : Á (Fin m)) (Υ : Fin m) : Fin m :=
  if h : ∃ w, æí ρ F q w then h.choose else Υ

def éí (F : Ó X m) (E0 : À (Á X)) (Υ k : Fin m) :
    À (Á X) :=
  ((univ : À X).offDiag.filter (fun p ↦ ¬ ρ p.1 p.2 ∧ (ŏ F p.1 p.2).Nonempty ∧
    s(p.1, p.2) ∉ E0 ∧ çç (ŏ F p.1 p.2) Υ = k)).image (fun p ↦ s(p.1, p.2))

def êâ (F : Ó X m) (Υ k : Fin m) : Ò m :=
  ((univ : Ñ m).offDiag.filter (fun p ↦ 𝕘 F p.1 p.2 ∧
    éð ρ F s(p.1, p.2) Υ = k)).image (fun p ↦ s(p.1, p.2))

variable {ρ}

lemma àí (ω : ∀ a b, ρ a b → ρ b a) {F : Ó X m}
    {c : À (Á X)} {Υ k : Fin m} {a b : X} :
    s(a, b) ∈ éí ρ F c Υ k ↔ a ≠ b ∧ ¬ ρ a b ∧ (ŏ F a b).Nonempty ∧
      s(a, b) ∉ c ∧ çç (ŏ F a b) Υ = k := by

  constructor
  · intro h
    obtain ⟨⟨l, j⟩, hp, he⟩ := à.1 h
    simp only [Ø, Ă, Ý, ä] at hp
    rcases ý.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · refine ⟨hp.1.symm, fun h ↦ hp.2.1 (ω _ _ h), ?_, ?_, ?_⟩
      · rw [𝕈]; exact hp.2.2.1
      · grind
      · rw [𝕈]; exact hp.2.2.2.2
  · rintro ⟨i, g, f, e, d⟩
    exact à.2 ⟨(a, b), by simp [i, g, f, e, d], rfl⟩
lemma âä {F : Ó X m} {Υ k : Fin m} {c d : Fin m} :
    s(c, d) ∈ êâ ρ F Υ k ↔ c ≠ d ∧ (𝕘 F c d ∨ 𝕘 F d c) ∧
      éð ρ F s(c, d) Υ = k := by

  constructor
  · intro h
    obtain ⟨⟨g, f⟩, hp, he⟩ := à.1 h
    simp only [Ø, Ă, Ý, ä] at hp
    rcases ý.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · grind
    · grind
  · rintro ⟨e, a | a, b⟩
    · exact à.2 ⟨(c, d), by simp [e, a, b], rfl⟩
    · exact à.2 ⟨(d, c), by simp [e.symm, a, Ę, b], Ę⟩
lemma 𝒣 {F : Ó X m} {y : Fin m} {a b : X}
    (h : 2 ≤ 𝓁 (ãç F y) a b) : ∃ y₁ y₂, y₁ ≠ y₂ ∧ s(y, y₁) ∈ ŏ F a b ∧ s(y, y₂) ∈ ŏ F a b := by
  rw [𝓁] at h
  have ⟨y₁, e, y₂, d, c⟩ :=
    Ķ.1 (show 1 < #(çè (ãç F y) a ∩ çè (ãç F y) b) by omega)
  simp [𝔆, àî] at e d
  exact ⟨y₁, y₂, c, by simp [e.1, e.2], by simp [d.1, d.2]⟩
lemma ââ {F : Ó X m} {y : Fin m} {R : À (X × Fin m)} :
    ãç (F \ R.image (fun p ↦ (p.1, s(y, p.2)))) y = ãç F y \ R := by grind [ãç, àî]
lemma éñ (ω : ∀ a b, ρ a b → ρ b a) (f : Ó X m)
    (O : À (Á X)) (Υ : Fin m) (T : ∀ p ∈ f, ¬ p.2.IsDiag)
    (ξ : ∀ x i, x ≠ i → ¬ ρ x i → Ŧ (ŏ f x i) ∨ š (ŏ f x i))
    (Κ : ∀ u v, u ≠ v → 𝕘 f u v → ∃ w, æí ρ f s(u, v) w)
    (Τ : ∀ x i, s(x, i) ∈ O → #(ŏ f x i) ≤ 1) :
    ∀ k ≤ m, ∃ Q ⊆ f, #f ≤ #Q + ∑ j ∈ (univ : Ñ m).filter (·.1 < k),
        (#(éí ρ f O Υ j) + #(êâ ρ f Υ j) + #(𝕄 (ãç f j) ρ)) ∧
      ∀ x i, x ≠ i → ¬ ρ x i → (ŏ f x i).Nonempty → s(x, i) ∉ O →
        (çç (ŏ f x i) Υ).1 < k → ∀ e ∈ ŏ Q x i, çç (ŏ f x i) Υ ∉ e := by

  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨f, subset_refl _, by simp, fun x i _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro Η
    have ⟨Q, n, Λ, Ρ⟩ := ih (by omega)
    set g : Fin m := ⟨k, by omega⟩ with H
    set L := ãç Q g with hL
    have M : L ⊆ ãç f g := èó n g

    have ζ : èô L ρ (éí ρ f O Υ g) (êâ ρ f Υ g) := by
      constructor
      · intro a b t ς l
        by_contra o
        have ⟨y₁, y₂, C, h1, β⟩ := 𝒣 ς
        have B := Ŵ n a b h1
        have A := Ŵ n a b β
        have F : (ŏ f a b).Nonempty := ⟨_, B⟩
        have P : s(a, b) ∉ O := by
          intro P
          have := Τ a b P
          have Χ : s(g, y₁) ≠ s(g, y₂) := fun h ↦ C (Ħ.1 h)
          have : 2 ≤ #(ŏ f a b) := 𝕆 B A Χ
          omega
        have W : çç (ŏ f a b) Υ ≠ g := fun W ↦
          l ((àí ω).2 ⟨t, o, F, P, W⟩)
        by_cases E : š (ŏ f a b)
        · have ⟨a', b', c', Ν, Μ, ε⟩ := E
          have J := çæ Ν Μ ε Υ
          rw [J] at W
          have U : a' < g := by
            have σ := ε ▸ B
            simp only [ἄ, ý] at σ
            rcases Ŀ W with h | h
            · omega
            · omega
          have ΢ := Ρ a b t o F P (by rw [J]; exact U)
          rw [J] at ΢
          have n1 := ΢ _ h1
          have n2 := ΢ _ β
          have σ := ε ▸ B
          have m2 := ε ▸ A
          simp only [ἄ, ý, Sym2.mem_iff] at σ m2 n1 n2
          omega
        · rcases ξ a b t o with hs | ht
          · have := 𝕠 B A C (æä hs E Υ)
            exact W this
          · grind
      · intro c d α ς l a ha b hb t
        have q : åç L c ∩ åç L d ⊆ Ş f s(c, g) ∩ Ş f s(d, g) := by
          intro z τ
          simp only [ã, âå, hL, àî, ŗ] at τ ⊢
          exact ⟨Ę ▸ n τ.1, Ę ▸ n τ.2⟩
        have r : 𝕘 f c d := ⟨g, ς.trans (Ú q)⟩
        have ⟨w, hw⟩ := Κ c d α r
        have Z : ∃ w, æí ρ f s(c, d) w := ⟨w, hw⟩
        have Α : éð ρ f s(c, d) Υ ≠ g := fun h ↦
          l (âä.2 ⟨α, Å r, h⟩)
        have K := ha
        simp only [ã, âå, hL, àî] at K
        have Ι : g ≠ c := fun h ↦ T _ (n K.1) (by simp [h])
        have Δ : g ≠ d := fun h ↦ T _ (n K.2) (by simp [h])
        have I : æí ρ f s(c, d) (éð ρ f s(c, d) Υ) := by
          rw [éð, dif_pos Z]; exact Z.choose_spec
        exact I c d g rfl Ι Δ (Ne.symm Α) a (q ha) b (q hb) t
    have ⟨R, hRL, hRc, hR⟩ := áõ ω #(éí ρ f O Υ g) L _ _ le_rfl ζ
    let N := Q \ R.image (fun p ↦ (p.1, s(g, p.2)))
    refine ⟨N, ð.trans n, ?_, ?_⟩
    · have Y : (univ : Ñ m).filter (·.1 < k + 1) =
          insert g ((univ : Ñ m).filter (·.1 < k)) := by
        ext j; simp only [Ø, Ý, ä, ñ, H, Fin.ext_iff]; omega
      have l : g ∉ (univ : Ñ m).filter (·.1 < k) := by simp [H]
      rw [Y, sum_insert l]
      have h1 : #Q ≤ #N + #R := by grind
      have ς : #(𝕄 L ρ) ≤ #(𝕄 (ãç f g) ρ) :=
        Ú (ãä M)
      omega
    · intro x i D o C P U e δ
      have he' := Ŵ ð x i δ
      by_cases hj : (çç (ŏ f x i) Υ).1 < k
      · grind
      · have V : çç (ŏ f x i) Υ = g := by
          rw [Fin.ext_iff, H]; simp only; omega
        rw [V]
        intro Γ
        have hT : s(x, i) ∈ éí ρ f O Υ g := (àí ω).2 ⟨D, o, C, P, V⟩
        have γ := hR x i hT D o
        obtain ⟨S, rfl⟩ : ∃ S, e = s(g, S) := by
          have ⟨S, υ⟩ := Sym2.mem_iff_exists.1 Γ
          exact ⟨S, υ⟩
        have Ο : ãç N g = L \ R := ââ
        have G : S ∈ çè (L \ R) x ∩ çè (L \ R) i := by
          rw [← Ο]
          simp only [Ť] at δ
          simp [δ.1, δ.2]
        rw [𝓁, Ļ] at γ
        rw [γ] at G
        exact absurd G (notMem_empty _)
end

section

variable {ρ : X → X → Prop}

def ő (ρ : X → X → Prop) (F : Ó X m) : À (X × X) :=
  (univ : À X).offDiag.filter (fun p ↦ ρ p.1 p.2 ∧ ¬ Ŧ (ŏ F p.1 p.2))

def ἆ (ρ : X → X → Prop) (x : X) : À X :=
  univ.filter (fun x' ↦ x' ≠ x ∧ ρ x x')

lemma éê {D : ℕ} (i : ∀ x, #(ἆ ρ x) ≤ D) (F : Ó X m) :
    ∑ j : Fin m, #(𝕄 (ãç F j) ρ) ≤
      Fintype.card X * D * D + m * (D * #(ő ρ F)) := by
  set C : À (X × X × X) := univ.filter (fun p ↦ p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧
    ρ p.1 p.2.1 ∧ ρ p.2.1 p.2.2) with o
  have g : ∀ j, 𝕄 (ãç F j) ρ ⊆ C := by grind [𝕄, ãç]
  set N : X × X × X → ℕ := fun p ↦ #(univ.filter (fun j : Ç m ↦ p ∈ 𝕄 (ãç F j) ρ))
  have b : ∑ j : Ç m, #(𝕄 (ãç F j) ρ) = ∑ p ∈ C, N p := by
    have w : ∀ j : Ç m, #(𝕄 (ãç F j) ρ) =
        ∑ p ∈ C, if p ∈ 𝕄 (ãç F j) ρ then 1 else 0 := by
      intro j
      rw [← ā]
      congr 1
      ext p
      simp only [Ø]
      exact ⟨fun h ↦ ⟨g j h, h⟩, fun h ↦ h.2⟩
    rw [ö rfl (fun j _ ↦ w j), Ī]
    apply ö rfl
    intro p _
    simp only [N, ā]
  have v : ∀ p ∈ C, N p ≤ 1 + if (p.1, p.2.1) ∈ ő ρ F then m else 0 := by
    intro p a
    split_ifs with u
    · calc N p ≤ #(Ê : Ñ m) := Ú (Ě _ _)
        _ = m := by simp
        _ ≤ 1 + m := by omega
    · by_contra f
      push Not at f
      have ⟨j₁, d₁, j₂, d₂, e⟩ := Ķ.1 (show 1 < N p by omega)
      simp only [Ø, Ý, ä, 𝕄] at d₁ d₂
      have ⟨y₁, y₂, t, G, E⟩ := 𝒣 d₁.2.2.2.1
      have ⟨z₁, z₂, r, B, A⟩ := 𝒣 d₂.2.2.2.1
      apply u
      simp only [ő, Ø, Ă, Ý, ä]
      refine ⟨d₁.1, d₁.2.2.2.2.2.1, ?_⟩
      rintro ⟨c, n⟩
      exact e ((𝕠 G E t n).symm.trans (𝕠 B A r n))
  have k : #C ≤ Fintype.card X * D * D := by
    calc #C ≤ #((Ê : À X).biUnion (fun x₁ ↦ (ἆ ρ x₁).biUnion
          (fun x₂ ↦ (ἆ ρ x₂).image (fun x₃ ↦ (x₁, x₂, x₃))))) := by
          apply Ú
          intro p a
          simp only [o, Ø, Ý, ä] at a
          simp only [ë, Ý, ä, à, ἆ, Ø]
          exact ⟨p.1, p.2.1, ⟨a.1.symm, a.2.2.1⟩, p.2.2, ⟨a.2.1.symm, a.2.2.2⟩, rfl⟩
      _ ≤ ∑ x₁ : X, #((ἆ ρ x₁).biUnion
          (fun x₂ ↦ (ἆ ρ x₂).image (fun x₃ ↦ (x₁, x₂, x₃)))) := é
      _ ≤ ∑ _x₁ : X, D * D := by
          apply â
          intro x₁ _
          calc _ ≤ ∑ x₂ ∈ ἆ ρ x₁, #((ἆ ρ x₂).image (fun x₃ ↦ (x₁, x₂, x₃))) :=
                é
            _ ≤ ∑ _x₂ ∈ ἆ ρ x₁, D :=
                â (fun x₂ _ ↦ ċ.trans (i x₂))
            _ ≤ D * D := by rw [õ, ï]; exact Ù _ (i x₁)
      _ = Fintype.card X * D * D := by rw [õ, ú, ï, ħ]
  have l : #{p ∈ C | (p.1, p.2.1) ∈ ő ρ F} ≤
      D * #(ő ρ F) := by
    calc _ ≤ #((ő ρ F).biUnion (fun q ↦ (ἆ ρ q.2).image
          (fun x₃ ↦ (q.1, q.2, x₃)))) := by
          apply Ú
          intro p a
          simp only [o, Ø, Ý, ä] at a
          simp only [ë, à, ἆ, Ø, Ý, ä]
          exact ⟨(p.1, p.2.1), a.2, p.2.2, ⟨a.1.2.1.symm, a.1.2.2.2⟩, rfl⟩
      _ ≤ ∑ q ∈ ő ρ F, #((ἆ ρ q.2).image (fun x₃ ↦ (q.1, q.2, x₃))) :=
          é
      _ ≤ ∑ _q ∈ ő ρ F, D := â (fun q _ ↦ ċ.trans (i q.2))
      _ = D * #(ő ρ F) := by rw [õ, ï, Č]
  rw [b]
  calc ∑ p ∈ C, N p ≤ ∑ p ∈ C, (1 + if (p.1, p.2.1) ∈ ő ρ F then m else 0) :=
        â v
    _ = #C + m * #{p ∈ C | (p.1, p.2.1) ∈ ő ρ F} := by
        rw [ď, sum_ite, sum_const_zero, add_zero]; simp [Č]
    _ ≤ _ := Ŏ k (Û _ l)
def 𝒻 (ρ : X → X → Prop) (F : Ó X m) : À (Á X) :=
  ((univ : À X).offDiag.filter (fun p ↦ ¬ ρ p.1 p.2 ∧
    (ŏ F p.1 p.2).Nonempty)).image (fun p ↦ s(p.1, p.2))

def éà (F : Ó X m) : Ò m :=
  ((univ : Ñ m).offDiag.filter (fun p ↦ 𝕘 F p.1 p.2)).image (fun p ↦ s(p.1, p.2))

lemma éã (ω : ∀ a b, ρ a b → ρ b a) (F : Ó X m)
    (f : À (Á X)) (Υ : Fin m) :
    ∑ j : Fin m, #(éí ρ F f Υ j) ≤ #(𝒻 ρ F \ f) := by

  rw [← ļ]
  · apply Ú
    intro q Ε
    obtain ⟨j, -, e⟩ := ë.1 Ε
    obtain ⟨⟨a, b⟩, -, rfl⟩ := à.1 e
    obtain ⟨k, i, h, g, -⟩ := (àí ω).1 e
    exact æ.2 ⟨à.2 ⟨(a, b), by simp [k, i, h], rfl⟩, g⟩
  · intro j _ l _ d
    rw [Function.onFun, á]
    intro q Ε c
    obtain ⟨⟨a, b⟩, -, rfl⟩ := à.1 Ε
    exact d (((àí ω).1 Ε).2.2.2.2.symm.trans ((àí ω).1 c).2.2.2.2)
lemma éâ (F : Ó X m) (Υ : Fin m) :
    ∑ j : Fin m, #(êâ ρ F Υ j) ≤ #(éà F) := by

  rw [← ļ]
  · apply Ú
    intro q Ε
    obtain ⟨j, -, f⟩ := ë.1 Ε
    obtain ⟨⟨c, d⟩, -, rfl⟩ := à.1 f
    obtain ⟨g, a, -⟩ := âä.1 f
    rcases a with a | a
    · exact à.2 ⟨(c, d), by simp [g, a], rfl⟩
    · exact à.2 ⟨(d, c), by simp [g.symm, a], Ę⟩
  · intro j _ h _ e
    rw [Function.onFun, á]
    intro q Ε b
    obtain ⟨⟨c, d⟩, -, rfl⟩ := à.1 Ε
    exact e ((âä.1 Ε).2.2.symm.trans (âä.1 b).2.2)
end

section

variable {ρ : X → X → Prop}

def Ś (F : Ó X m) (τ : Ò m) : À X :=
  univ.filter (fun x ↦ ∀ e ∈ τ, (x, e) ∈ F)

@[simp] lemma 𝕊 {F : Ó X m} {τ : Ò m} {x : X} :
    x ∈ Ś F τ ↔ ∀ e ∈ τ, (x, e) ∈ F := by simp [Ś]

lemma áè {F a : Ó X m} (h : a ⊆ F) (τ : Ò m) :
    Ś a τ ⊆ Ś F τ := by grind [Ś, 𝕊]
lemma èá {a b c : Fin m} (e : a < b) (d : b < c) : #(Ŝ a b c) = 3 := by grind [Ŝ]
lemma š.card_eq {S : Ò m} (h : š S) : #S = 3 := by
  obtain ⟨a, b, c, e, d, rfl⟩ := h
  exact èá e d
lemma š.not_star {S : Ò m} (h : š S) : ¬ Ŧ S := by
  obtain ⟨a, b, c, e, d, rfl⟩ := h
  exact ãî e d
lemma 𝕛 {S T : Ò m} (h : T ⊆ S) (a : Ŧ S) : Ŧ T := by
  have ⟨c, d⟩ := a
  exact ⟨c, fun e b ↦ d e (h b)⟩
def ů (ρ : X → X → Prop) (F : Ó X m) : Prop :=
  ∀ x x', x ≠ x' → ¬ ρ x x' → Ŧ (ŏ F x x') ∨ š (ŏ F x x')

omit [Â X] in
lemma ů.mono {F k : Ó X m} (h : k ⊆ F) (v : ů ρ F) :
    ů ρ k := by
  intro x g n p
  rcases v x g n p with q | u
  · exact Å (𝕛 (Ŵ h x g) q)
  · by_cases q : Ŧ (ŏ k x g)
    · grind
    · rcases (show Ŧ (ŏ k x g) ∨ š (ŏ k x g) from by
        have ⟨a, b, c, y, w, t⟩ := u
        by_cases j : ŏ k x g = ŏ F x g
        · exact Æ ⟨a, b, c, y, w, j.trans t⟩
        · 
          left
          have d := Ŵ h x g
          rw [t] at d j
          obtain ⟨e, r, o⟩ : ∃ e ∈ Ŝ a b c, e ∉ ŏ k x g := by
            by_contra! i
            exact j (ç d (Ú i))
          simp [ἄ] at r
          rcases r with rfl | rfl | rfl
          · refine ⟨c, fun f l ↦ ?_⟩
            have := d l
            simp [ἄ] at this
            rcases this with rfl | rfl | rfl
            · grind
            · simp
            · simp
          · refine ⟨a, fun f l ↦ ?_⟩
            have := d l
            simp [ἄ] at this
            rcases this with rfl | rfl | rfl
            · simp
            · grind
            · simp
          · refine ⟨b, fun f l ↦ ?_⟩
            have := d l
            simp [ἄ] at this
            rcases this with rfl | rfl | rfl
            · simp
            · simp
            · exact absurd l o) with z | z
      · grind
      · grind
lemma ų {F : Ó X m} (i : ů ρ F)
    {τ : Ò m} (e : š τ) {x b : X} (j : x ∈ Ś F τ) (f : b ∈ Ś F τ)
    (c : x ≠ b) (d : ¬ ρ x b) : ŏ F x b = τ := by
  have a : τ ⊆ ŏ F x b := by grind [ŏ, Ť, 𝕊]
  rcases i x b c d with h | g
  · exact absurd (𝕛 a h) e.not_star
  · symm
    exact ç a (by rw [g.card_eq, e.card_eq])
def Ŕ (ρ : X → X → Prop) (F : Ó X m) (x x' : X) : Prop :=
  x ≠ x' ∧ ¬ ρ x x' ∧ š (ŏ F x x')

lemma Ŕ.of_sub {F b : Ó X m} (h : b ⊆ F) (i : ů ρ F)
    {x c : X} (j : Ŕ ρ b x c) : ŏ F x c = ŏ b x c := by
  have ⟨a, d, g⟩ := j
  refine (ų i g ?_ ?_ a d)
  · rw [𝕊]; intro e f; exact h ((Ť b).1 f).1
  · rw [𝕊]; intro e f; exact h ((Ť b).1 f).2
def Ἁ (ρ : X → X → Prop) (F : Ó X m) : Prop :=
  ∀ x₁ x₁' x₂ x₂', Ŕ ρ F x₁ x₁' → Ŕ ρ F x₂ x₂' →
    (ŏ F x₁ x₁' ∩ ŏ F x₂ x₂').Nonempty → ŏ F x₁ x₁' = ŏ F x₂ x₂'

lemma Ŕ.mono_of_sub {F c : Ó X m} (h : c ⊆ F)
    (d : ů ρ F) {x b : X} (a : Ŕ ρ c x b) : Ŕ ρ F x b :=
  ⟨a.1, a.2.1, (a.of_sub h d) ▸ a.2.2⟩
lemma Ἁ.mono {F d : Ó X m} (h : d ⊆ F) (ξ : ů ρ F)
    (e : Ἁ ρ F) : Ἁ ρ d := by
  intro x₁ x₁' x₂ x₂' c b a
  rw [← c.of_sub h ξ, ← b.of_sub h ξ] at a ⊢
  exact e _ _ _ _ (c.mono_of_sub h ξ) (b.mono_of_sub h ξ) a
def 𝔓 (ρ : X → X → Prop) (F : Ó X m) :
    À (Ò m) :=
  univ.filter (fun τ ↦ ∃ p q, Ŕ ρ F p q ∧ ŏ F p q = τ)

lemma Ἂ {F : Ó X m} {τ : Ò m} :
    τ ∈ 𝔓 ρ F ↔ ∃ p q, Ŕ ρ F p q ∧ ŏ F p q = τ := by

  simp [𝔓]

lemma Ŕ.mem_ker {F : Ó X m} {x a : X}
    (_hb : Ŕ ρ F x a) : x ∈ Ś F (ŏ F x a) ∧ a ∈ Ś F (ŏ F x a) := by aesop
end

section

variable {ρ : X → X → Prop}

def áç (ρ : X → X → Prop) (F : Ó X m) : À (X × X × X) :=
  univ.filter (fun t ↦ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧ ¬ ρ t.1 t.2.1 ∧
    ρ t.2.1 t.2.2 ∧ š (ŏ F t.1 t.2.1) ∧ t.2.2 ∈ Ś F (ŏ F t.1 t.2.1))

def ś (ρ : X → X → Prop) (F : Ó X m) :
    Ó X m :=
  F \ (áç ρ F).biUnion (fun t ↦ ({t.1, t.2.1, t.2.2} : À X) ×ˢ ŏ F t.1 t.2.1)

lemma Ἄ (F : Ó X m) : ś ρ F ⊆ F := ð

lemma äñ (F : Ó X m) :
    #F ≤ #(ś ρ F) + 9 * (Fintype.card X * #(ő ρ F)) := by
  set D := (áç ρ F).biUnion (fun t ↦ ({t.1, t.2.1, t.2.2} : À X) ×ˢ ŏ F t.1 t.2.1)
  have g : #F ≤ #(ś ρ F) + #D := by grind [ś]
  have f : #D ≤ 9 * #(áç ρ F) := by
    calc #D ≤ ∑ t ∈ áç ρ F, #(({t.1, t.2.1, t.2.2} : À X) ×ˢ ŏ F t.1 t.2.1) :=
          é
      _ ≤ ∑ _t ∈ áç ρ F, 9 := by
          apply â
          intro t a
          simp only [áç, Ø, Ý, ä] at a
          rw [Đ, a.2.2.2.2.2.1.card_eq]
          have : #({t.1, t.2.1, t.2.2} : À X) ≤ 3 := card_le_three
          omega
      _ = 9 * #(áç ρ F) := by rw [õ, ï, Č]
  have d : #(áç ρ F) ≤ Fintype.card X * #(ő ρ F) := by
    calc #(áç ρ F) ≤ #((Ê : À X) ×ˢ ő ρ F) := by
          apply å (fun t ↦ (t.1, (t.2.1, t.2.2)))
          · intro t a
            simp only [áç, į, Ý, ä, Ė] at a
            simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, ä, ę,
              ő, Ø, Ă]
            refine ⟨⟨Ý _, Ý _, a.2.1⟩, a.2.2.2.2.1, fun c ↦ ?_⟩
            apply a.2.2.2.2.2.1.not_star
            refine 𝕛 (fun e b ↦ ?_) c
            rw [Ť]
            exact ⟨((Ť F).1 b).2, 𝕊.1 a.2.2.2.2.2.2 e b⟩
          · simp
      _ = _ := by rw [Đ, ú]
  omega
lemma áí (ω : ∀ a b, ρ a b → ρ b a) {F : Ó X m}
    (H : ů ρ F) {p q : X} (o : Ŕ ρ (ś ρ F) p q)
    {a b : X} (O : a ∈ Ś (ś ρ F) (ŏ (ś ρ F) p q))
    (I : b ∈ Ś (ś ρ F) (ŏ (ś ρ F) p q)) (J : a ≠ b) :
    ¬ ρ a b := by

  set i := ś ρ F
  set τ := ŏ i p q with M
  have g := o.2.2
  have ⟨N, Ε⟩ := o.mem_ker
  have h : ∀ z, z ∈ Ś i τ → z ∈ Ś F τ := fun z u ↦ áè (Ἄ F) τ u
  
  have j : ∀ t ∈ áç ρ F, ŏ F t.1 t.2.1 = τ →
      ∀ z ∈ ({t.1, t.2.1, t.2.2} : À X), z ∉ Ś i τ := by
    intro t w d z u r
    obtain ⟨e, B⟩ : τ.Nonempty := by rw [← î, g.card_eq]; norm_num
    have n := 𝕊.1 r e B
    simp only [i, ś, æ, ë, í, not_exists, not_and] at n
    exact n.2 t w u (by rw [d]; exact B)
  have mk : ∀ x f c, x ∈ Ś i τ → f ∈ Ś i τ → c ∈ Ś i τ → x ≠ f → f ≠ c →
      x ≠ c → ¬ ρ x f → ρ f c → False := by
    intro x f c y v k n L K l D
    have d := ų H g (h x y) (h f v) n l
    have w : (x, f, c) ∈ áç ρ F := by
      simp only [áç, Ø, Ý, ä]
      exact ⟨n, L, K, l, D, d ▸ g, d ▸ h c k⟩
    exact j _ w d x (by simp) y
  intro D
  have E := o.1
  have A := o.2.1
  by_cases G : p = a
  · grind
  · by_cases C : ρ p a
    · grind
    · grind
end

section

variable {ρ : X → X → Prop}

def Ἀ (K : À X) : À X :=
  if h : 3 ≤ #K then (exists_subset_card_eq h).choose else K

omit [Â X] [Ã X] in
lemma 𝔜 (K : À X) : Ἀ K ⊆ K := by grind [Ἀ]
omit [Â X] [Ã X] in
lemma âï (K : À X) : #(Ἀ K) ≤ 3 := by grind [Ἀ]
omit [Â X] [Ã X] in
lemma åõ (K : À X) (h : 3 ≤ #K) : #(Ἀ K) = 3 := by grind [Ἀ]
omit [Â X] in
lemma 𝔘 (K : À X) (h : #K < 3) : K \ Ἀ K = ∅ := by grind [Ἀ]
def ŧ (ρ : X → X → Prop) (F : Ó X m) :
    Ó X m :=
  F \ (𝔓 ρ F).biUnion (fun τ ↦ (Ś F τ \ Ἀ (Ś F τ)) ×ˢ τ)

lemma Ž (F : Ó X m) : ŧ ρ F ⊆ F := ð

lemma 𝓞 (ω : ∀ a b, ρ a b → ρ b a) {F : Ó X m} {a b : X} :
    s(a, b) ∈ 𝒻 ρ F ↔ a ≠ b ∧ ¬ ρ a b ∧ (ŏ F a b).Nonempty := by

  constructor
  · intro h
    obtain ⟨⟨g, f⟩, hp, he⟩ := à.1 h
    simp only [Ø, Ă, Ý, ä] at hp
    rcases ý.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · exact ⟨hp.1.symm, fun h ↦ hp.2.1 (ω _ _ h), by rw [𝕈]; exact hp.2.2⟩
  · rintro ⟨e, d, c⟩
    exact à.2 ⟨(a, b), by simp [e, d, c], rfl⟩
lemma 𝔊 (ω : ∀ a b, ρ a b → ρ b a) {F c : Ó X m}
    (h : c ⊆ F) : 𝒻 ρ c ⊆ 𝒻 ρ F := by
  intro q Ε
  obtain ⟨⟨a, b⟩, -, rfl⟩ := à.1 Ε
  obtain ⟨g, f, ⟨e, d⟩⟩ := (𝓞 ω).1 Ε
  exact (𝓞 ω).2 ⟨g, f, ⟨e, Ŵ h a b d⟩⟩
lemma äð (ω : ∀ a b, ρ a b → ρ b a) {F : Ó X m}
    (L : ů ρ F) :
    #(ś ρ F) + #(𝒻 ρ (ŧ ρ (ś ρ F))) ≤ #(ŧ ρ (ś ρ F)) + #(𝒻 ρ (ś ρ F)) := by

  set f := ś ρ F
  set o := ŧ ρ f
  have ξ : ů ρ f := L.mono (Ἄ F)
  set D := (𝔓 ρ f).biUnion (fun τ ↦ (Ś f τ \ Ἀ (Ś f τ)) ×ˢ τ)
  have R : #o = #(f \ D) := by unfold o ŧ; convert rfl
  have M : #f ≤ #o + #D := by grind
  set P := (𝔓 ρ f).biUnion (fun τ ↦
    ((Ś f τ \ Ἀ (Ś f τ)) ×ˢ Ἀ (Ś f τ)).image (fun p ↦ s(p.1, p.2)))
  
  have d : ∀ τ ∈ 𝔓 ρ f, š τ ∧ ∀ z ∈ Ś f τ, ∀ w ∈ Ś f τ, z ≠ w →
      ¬ ρ z w ∧ ŏ f z w = τ := by
    intro τ k
    obtain ⟨p, q, r, rfl⟩ := Ἂ.1 k
    refine ⟨r.2.2, fun z J w K c ↦ ?_⟩
    have l := áí ω L r J K c
    exact ⟨l, ų ξ r.2.2 J K c l⟩
  have V : #D ≤ #P := by
    calc #D ≤ ∑ τ ∈ 𝔓 ρ f, #((Ś f τ \ Ἀ (Ś f τ)) ×ˢ τ) := é
      _ ≤ ∑ τ ∈ 𝔓 ρ f, #(((Ś f τ \ Ἀ (Ś f τ)) ×ˢ Ἀ (Ś f τ)).image
            (fun p ↦ s(p.1, p.2))) := by
          apply â
          intro τ k
          rw [Ĩ]
          · rw [Đ, Đ]
            by_cases S : 3 ≤ #(Ś f τ)
            · rw [åõ _ S, (d τ k).1.card_eq]
            · rw [𝔘 _ (by omega)]; simp
          · intro p O U C h
            simp only [coe_product, Set.mem_prod, ę, æ] at O C
            rcases ý.1 h with ⟨M, T⟩ | ⟨M, T⟩
            · grind
            · grind
      _ = #P := by
          rw [ļ]
          intro τ k N y E
          rw [Function.onFun, á]
          intro q Ε B
          obtain ⟨⟨z, w⟩, c, rfl⟩ := à.1 Ε
          obtain ⟨⟨H, I⟩, hzw', x⟩ := à.1 B
          simp only [í, æ] at c hzw'
          have g : z ≠ w := fun h ↦ c.1.2 (h ▸ c.2)
          have i : H ≠ I := fun h ↦ hzw'.1.2 (h ▸ hzw'.2)
          apply E
          rw [← (((d τ k).2 z c.1.1 w (𝔜 _ c.2) g).2), ← (((d N y).2 H hzw'.1.1 I (𝔜 _ hzw'.2) i).2)]
          rcases ý.1 x with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact 𝕈 _ _ _
  have t : P ⊆ 𝒻 ρ f \ 𝒻 ρ o := by
    intro q Ε
    have ⟨τ, k, Ε⟩ := ë.1 Ε
    obtain ⟨⟨z, w⟩, c, rfl⟩ := à.1 Ε
    simp only [í, æ] at c
    have g : z ≠ w := fun h ↦ c.1.2 (h ▸ c.2)
    have ⟨l, v⟩ := (d τ k).2 z c.1.1 w (𝔜 _ c.2) g
    have u : τ.Nonempty := by rw [← î, (d τ k).1.card_eq]; norm_num
    refine æ.2 ⟨(𝓞 ω).2 ⟨g, l, v ▸ u⟩, fun h ↦ ?_⟩
    obtain ⟨-, -, ⟨e, x⟩⟩ := (𝓞 ω).1 h
    have G : e ∈ τ := v ▸ Ŵ (Ž f) z w x
    have n : (z, e) ∈ o := ((Ť o).1 x).1
    have : (z, e) ∈ D := ë.2 ⟨τ, k, í.2 ⟨æ.2 c.1, G⟩⟩
    have A : (z, e) ∈ f \ D := by
      unfold o ŧ at n; convert n using 2
    exact (æ.1 A).2 this
  have Q := Ú t
  have j : 𝒻 ρ o ⊆ 𝒻 ρ f := 𝔊 ω (Ž f)
  rw [ù j] at Q
  have := Ú j
  omega
lemma áì (ω : ∀ a b, ρ a b → ρ b a) {F : Ó X m}
    (r : ů ρ F) {p q : X}
    (u : Ŕ ρ (ŧ ρ (ś ρ F)) p q) :
    (∀ a ∈ Ś (ŧ ρ (ś ρ F)) (ŏ (ŧ ρ (ś ρ F)) p q),
      ∀ b ∈ Ś (ŧ ρ (ś ρ F)) (ŏ (ŧ ρ (ś ρ F)) p q),
        a ≠ b → ¬ ρ a b) ∧
    #(Ś (ŧ ρ (ś ρ F)) (ŏ (ŧ ρ (ś ρ F)) p q)) ≤ 3 := by

  set c := ś ρ F
  set g := ŧ ρ c
  have ξ : ů ρ c := r.mono (Ἄ F)
  have f := u.mono_of_sub (Ž c) ξ
  have n : ŏ c p q = ŏ g p q := u.of_sub (Ž c) ξ
  have d : Ś g (ŏ g p q) ⊆ Ś c (ŏ c p q) := by
    rw [n]; exact áè (Ž c) _
  refine ⟨fun a w b j k ↦ áí ω r f (d w) (d j) k, ?_⟩
  have l := Ἂ.2 ⟨p, q, f, rfl⟩
  have h : Ś g (ŏ g p q) ⊆ Ἀ (Ś c (ŏ c p q)) := by
    intro z o
    by_contra i
    obtain ⟨e, t⟩ : (ŏ c p q).Nonempty := by rw [← î, f.2.2.card_eq]; norm_num
    have v : (z, e) ∈ g := 𝕊.1 o e (n ▸ t)
    have y : (z, e) ∈ (𝔓 ρ c).biUnion (fun τ ↦ (Ś c τ \ Ἀ (Ś c τ)) ×ˢ τ) :=
      ë.2 ⟨_, l, í.2 ⟨æ.2 ⟨d o, i⟩, t⟩⟩
    have x : (z, e) ∈ c \ (𝔓 ρ c).biUnion (fun τ ↦ (Ś c τ \ Ἀ (Ś c τ)) ×ˢ τ) := by
      unfold g ŧ at v; convert v using 2
    exact (æ.1 x).2 y
  exact (Ú h).trans (âï _)
end

section

variable {ρ : X → X → Prop}

def 𝓍 (ρ : X → X → Prop) (F : Ó X m) (τ : Ò m) :
    Prop :=
  ∃ x ∈ Ś F τ, ∃ x'' ∈ Ś F τ, ∃ x', x ≠ x'' ∧ x ≠ x' ∧ x' ≠ x'' ∧ ρ x x' ∧ ρ x' x''

def 𝕪 (ρ : X → X → Prop) (F : Ó X m) :
    Ó X m :=
  F \ ((𝔓 ρ F).filter (𝓍 ρ F)).biUnion (fun τ ↦ Ś F τ ×ˢ τ)

lemma 𝕝 (F : Ó X m) : 𝕪 ρ F ⊆ F := ð

lemma åä {D : ℕ} (b : ∀ x, #(ἆ ρ x) ≤ D) :
    #((univ : À (X × X × X)).filter (fun p ↦ p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧
      ρ p.1 p.2.1 ∧ ρ p.2.1 p.2.2)) ≤ Fintype.card X * D * D := by
  calc _ ≤ #((Ê : À X).biUnion (fun x₁ ↦ (ἆ ρ x₁).biUnion
        (fun x₂ ↦ (ἆ ρ x₂).image (fun x₃ ↦ (x₁, x₂, x₃))))) := by
        apply Ú
        intro p a
        simp only [Ø, Ý, ä] at a
        simp only [ë, Ý, ä, à, ἆ, Ø]
        exact ⟨p.1, p.2.1, ⟨a.1.symm, a.2.2.1⟩, p.2.2, ⟨a.2.1.symm, a.2.2.2⟩, rfl⟩
    _ ≤ ∑ x₁ : X, #((ἆ ρ x₁).biUnion
        (fun x₂ ↦ (ἆ ρ x₂).image (fun x₃ ↦ (x₁, x₂, x₃)))) := é
    _ ≤ ∑ _x₁ : X, D * D := by
        apply â
        intro x₁ _
        calc _ ≤ ∑ x₂ ∈ ἆ ρ x₁, #((ἆ ρ x₂).image (fun x₃ ↦ (x₁, x₂, x₃))) :=
              é
          _ ≤ ∑ _x₂ ∈ ἆ ρ x₁, D :=
              â (fun x₂ _ ↦ ċ.trans (b x₂))
          _ ≤ D * D := by rw [õ, ï]; exact Ù _ (b x₁)
    _ = Fintype.card X * D * D := by rw [õ, ú, ï, ħ]
lemma äï (ω : ∀ a b, ρ a b → ρ b a) {D : ℕ}
    (S : ∀ x, #(ἆ ρ x) ≤ D) {F : Ó X m} (K : ů ρ F) :
    #(ŧ ρ (ś ρ F)) ≤ #(𝕪 ρ (ŧ ρ (ś ρ F))) + 9 * (Fintype.card X * D * D) := by

  set d := ŧ ρ (ś ρ F)
  have θ : ů ρ d := (K.mono (Ἄ F)).mono (Ž _)
  set c := (𝔓 ρ d).filter (𝓍 ρ d)
  set y := c.biUnion (fun τ ↦ Ś d τ ×ˢ τ)
  have R : #(𝕪 ρ d) = #(d \ y) := by unfold 𝕪; convert rfl
  have v : #d ≤ #(𝕪 ρ d) + #y := by grind
  have e : ∀ τ ∈ 𝔓 ρ d, š τ ∧ #(Ś d τ) ≤ 3 ∧
      ∀ z ∈ Ś d τ, ∀ w ∈ Ś d τ, z ≠ w → ŏ d z w = τ := by
    intro τ g
    obtain ⟨p, q, i, rfl⟩ := Ἂ.1 g
    have ⟨n, E⟩ := áì ω K i
    exact ⟨i.2.2, E, fun z I w J k ↦
      ų θ i.2.2 I J k (n z I w J k)⟩
  have u : #y ≤ 9 * #c := by
    calc #y ≤ ∑ τ ∈ c, #(Ś d τ ×ˢ τ) := é
      _ ≤ ∑ _τ ∈ c, 9 := by
          apply â
          intro τ g
          have := e τ (Ø.1 g).1
          rw [Đ, this.1.card_eq]
          omega
      _ = 9 * #c := by rw [õ, ï, Č]
  have r : #c ≤ Fintype.card X * D * D := by
    have o : ∀ τ ∈ c, ∃ t : X × X × X, t.1 ∈ Ś d τ ∧ t.2.2 ∈ Ś d τ ∧ t.1 ≠ t.2.2 ∧
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ ρ t.1 t.2.1 ∧ ρ t.2.1 t.2.2 := by
      intro τ g
      have ⟨x, Q, A, l, O, v, u, r, G, T⟩ := (Ø.1 g).2
      exact ⟨(x, O, A), Q, l, v, u, r, G, T⟩
    rcases c.eq_empty_or_nonempty with L | ⟨N, B⟩
    · grind
    obtain ⟨P, -⟩ := o N B
    have : Nonempty (X × X × X) := ⟨P⟩
    choose! f C using o
    refine ī ?_ (åä S)
    apply å f
    · intro τ g
      obtain ⟨-, -, -, v, u, r, G⟩ := C τ g
      simp
      exact ⟨v, u, r, G⟩
    · intro τ g H j h
      obtain ⟨Y, W, M, -⟩ := C τ g
      obtain ⟨V, U, -⟩ := C H j
      rw [← ((e τ (Ø.1 g).1).2.2 _ Y _ W M), ← ((e H (Ø.1 j).1).2.2 _ V _ U (h ▸ M)), h]
  omega
lemma åì (ω : ∀ a b, ρ a b → ρ b a) {F : Ó X m}
    (t : ů ρ F) {p q : X}
    (u : Ŕ ρ (𝕪 ρ (ŧ ρ (ś ρ F))) p q) :
    let f := 𝕪 ρ (ŧ ρ (ś ρ F))
    (∀ a ∈ Ś f (ŏ f p q), ∀ b ∈ Ś f (ŏ f p q), a ≠ b → ¬ ρ a b) ∧
    #(Ś f (ŏ f p q)) ≤ 3 ∧ ¬ 𝓍 ρ f (ŏ f p q) := by

  intro f
  set d := ŧ ρ (ś ρ F)
  have θ : ů ρ d := (t.mono (Ἄ F)).mono (Ž _)
  have g := u.mono_of_sub (𝕝 d) θ
  have w : ŏ d p q = ŏ f p q := u.of_sub (𝕝 d) θ
  have c : Ś f (ŏ f p q) ⊆ Ś d (ŏ d p q) := by
    rw [w]; exact áè (𝕝 d) _
  have ⟨j, n⟩ := áì ω t g
  refine ⟨fun a A b o r ↦ j a (c A) b (c o) r,
    (Ú c).trans n, ?_⟩
  rintro ⟨x, y, l, h, v, G, E, D, C, B⟩
  have k : ŏ d p q ∈ (𝔓 ρ d).filter (𝓍 ρ d) :=
    Ø.2 ⟨Ἂ.2 ⟨p, q, g, rfl⟩, x, c y, l, c h, v, G, E, D, C, B⟩
  obtain ⟨e, z⟩ : (ŏ d p q).Nonempty := by rw [← î, g.2.2.card_eq]; norm_num
  have i : (p, e) ∈ d \ ((𝔓 ρ d).filter (𝓍 ρ d)).biUnion
      (fun τ ↦ Ś d τ ×ˢ τ) := by grind [𝔓, 𝓍, Ś, 𝕪]
  apply (æ.1 i).2
  exact ë.2 ⟨_, k, í.2 ⟨g.mem_ker.1, z⟩⟩
end

section

variable {ρ : X → X → Prop}

lemma áá {G : Ó X m} (θ : Ἁ ρ G)
    {τ a : Ò m} (d : τ ∈ 𝔓 ρ G) (b : a ∈ 𝔓 ρ G)
    (c : (τ ∩ a).Nonempty) : τ = a := by grind [Ἁ, 𝔓, Ἂ]
lemma 𝕏 {G : Ó X m} {τ : Ò m}
    (b : τ ∈ 𝔓 ρ G) : š τ := by
  obtain ⟨p, q, a, rfl⟩ := Ἂ.1 b
  exact a.2.2
def ř (Υ : Fin m) (τ : Ò m) : Fin m × Fin m × Fin m :=
  if h : š τ then (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)
  else (Υ, Υ, Υ)

lemma 𝓂 (Υ : Fin m) {τ : Ò m} (h : š τ) :
    (ř Υ τ).1 < (ř Υ τ).2.1 ∧ (ř Υ τ).2.1 < (ř Υ τ).2.2 ∧
      τ = Ŝ (ř Υ τ).1 (ř Υ τ).2.1 (ř Υ τ).2.2 := by grind [š, ř, Ŝ]
def ż (ρ : X → X → Prop) (A : À X) : Prop :=
  ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ ρ u v

def 𝕢 (ρ : X → X → Prop) (G : Ó X m) (Υ : Fin m)
    (τ : Ò m) : Á (Fin m) :=
  if ż ρ (Ş G s((ř Υ τ).1, (ř Υ τ).2.1)) then
    s((ř Υ τ).1, (ř Υ τ).2.1) else s((ř Υ τ).1, (ř Υ τ).2.2)

def 𝒴 (G : Ó X m) (x0 : X) (τ : Ò m) : X :=
  if h : (Ś G τ).Nonempty then h.choose else x0

lemma 𝒼 {G : Ó X m} (a : X) {τ : Ò m}
    (h : (Ś G τ).Nonempty) : 𝒴 G a τ ∈ Ś G τ := by grind [Ś, 𝒴]
def 𝔒 (ρ : X → X → Prop) (G : Ó X m) :
    À (Ò m) :=
  (𝔓 ρ G).filter (fun τ ↦ #(Ś G τ) = 3)

def 𝓒 (ρ : X → X → Prop) (G : Ó X m) (Υ : Fin m)
    (x0 : X) : Ó X m :=
  (𝔒 ρ G).biUnion (fun τ ↦ {𝒴 G x0 τ} ×ˢ (τ.erase (𝕢 ρ G Υ τ)))

def âã (ρ : X → X → Prop) (G : Ó X m) (x0 : X) :
    À (Á X) :=
  (𝔒 ρ G).biUnion (fun τ ↦ ((Ś G τ).erase (𝒴 G x0 τ)).image
    (fun w ↦ s(w, 𝒴 G x0 τ)))

lemma âî (Υ : Fin m) {G : Ó X m} {τ : Ò m}
    (h : š τ) : 𝕢 ρ G Υ τ ∈ τ := by grind [š, 𝕢, ř, Ŝ]
lemma åá (Υ : Fin m) {G : Ó X m} {τ : Ò m}
    (h : š τ) : 𝕢 ρ G Υ τ ≠ s((ř Υ τ).2.1, (ř Υ τ).2.2) := by grind [š, 𝕢, ř]
lemma 𝒲 {G : Ó X m} (θ : Ἁ ρ G) (Υ : Fin m) (g : X)
    {τ : Ò m} (i : τ ∈ 𝔓 ρ G) {z : X} {e : Á (Fin m)}
    (h : e ∈ τ) :
    (z, e) ∈ G \ 𝓒 ρ G Υ g ↔ (z, e) ∈ G ∧
      ¬ (τ ∈ 𝔒 ρ G ∧ z = 𝒴 G g τ ∧ e ≠ 𝕢 ρ G Υ τ) := by

  rw [æ]
  apply and_congr_right
  intro _
  constructor
  · intro a ⟨h3, hz, hke⟩
    apply a
    exact ë.2 ⟨τ, h3, í.2 ⟨by simp [hz], ÿ.2 ⟨hke, h⟩⟩⟩
  · intro a j
    have ⟨k, c, d⟩ := ë.1 j
    rw [í, ê, ÿ] at d
    have b := (Ø.1 c).1
    have f := áá θ b i ⟨e, ã.2 ⟨d.2.2, h⟩⟩
    subst f
    exact a ⟨c, d.1, d.2.1⟩
def àô (ρ : X → X → Prop) (G : Ó X m) : Prop :=
  ∀ σ ∈ 𝔓 ρ G, (∀ a ∈ Ś G σ, ∀ b ∈ Ś G σ, a ≠ b → ¬ ρ a b) ∧
    #(Ś G σ) ≤ 3 ∧ ¬ 𝓍 ρ G σ

lemma çõ {G : Ó X m} (ξ : ů ρ G) (_hg2 : Ἁ ρ G)
    (ο : àô ρ G) (Υ : Fin m) (b : X) :
    #G ≤ #(G \ 𝓒 ρ G Υ b) + #(âã ρ G b) := by

  have k : #G ≤ #(G \ 𝓒 ρ G Υ b) + #(𝓒 ρ G Υ b) := by grind
  have j : #(𝓒 ρ G Υ b) ≤ ∑ _τ ∈ 𝔒 ρ G, 2 := by
    calc _ ≤ ∑ τ ∈ 𝔒 ρ G, #({𝒴 G b τ} ×ˢ (τ.erase (𝕢 ρ G Υ τ))) :=
          é
      _ ≤ _ := by
          apply â
          intro τ d
          have o := 𝕏 (Ø.1 d).1
          rw [Đ, Ĵ, ì (âî Υ o), o.card_eq]
  have y : #(âã ρ G b) = ∑ _τ ∈ 𝔒 ρ G, 2 := by
    rw [âã, ļ]
    · apply ö rfl
      intro τ d
      have r := (Ø.1 d).2
      have a : (Ś G τ).Nonempty := by rw [← î, r]; norm_num
      rw [Ĩ, ì (𝒼 b a), r]
      intro w _ l _ h
      simpa using Ħ.1 (by simpa [Ę] using h)
    · intro τ d t f a
      rw [Function.onFun, á]
      intro q Ε i
      obtain ⟨w, u, rfl⟩ := à.1 Ε
      have ⟨l, g, x⟩ := à.1 i
      have p : ∀ σ ∈ 𝔒 ρ G, ∀ v ∈ (Ś G σ).erase (𝒴 G b σ),
          ŏ G v (𝒴 G b σ) = σ := by
        intro σ n v e
        have c := (Ø.1 n).1
        have a : (Ś G σ).Nonempty := by
          rw [← î, (Ø.1 n).2]; norm_num
        exact ų ξ (𝕏 c) (ô e) (𝒼 b a)
          (Ľ e) ((ο σ c).1 _ (ô e) _ (𝒼 b a)
            (Ľ e))
      apply a
      rw [← p τ d w u, ← p t f l g]
      rcases ý.1 x with ⟨k, j⟩ | ⟨k, j⟩
      · grind
      · rw [k, j, 𝕈]
  omega
lemma 𝒾 {G : Ó X m} (a : X) {q : Á X} :
    q ∈ âã ρ G a ↔ ∃ τ ∈ 𝔒 ρ G, ∃ w ∈ (Ś G τ).erase (𝒴 G a τ),
      q = s(w, 𝒴 G a τ) := by simp [âã, 𝔒, Ś, 𝒴]; grind
lemma Ἆ {G : Ó X m} {τ : Ò m}
    (a : τ ∈ 𝔒 ρ G) : (Ś G τ).Nonempty := by
  rw [← î, (Ø.1 a).2]; norm_num
lemma àõ {G : Ó X m} (ξ : ů ρ G) (θ : Ἁ ρ G)
    (ο : àô ρ G) (Υ : Fin m) (b : X) {τ : Ò m}
    (i : τ ∈ 𝔒 ρ G) {w : X} (n : w ∈ (Ś G τ).erase (𝒴 G b τ)) :
    ŏ G w (𝒴 G b τ) = τ ∧
    ŏ (G \ 𝓒 ρ G Υ b) w (𝒴 G b τ) ⊆ {𝕢 ρ G Υ τ} ∧
    𝕢 ρ G Υ τ ∈ ŏ (G \ 𝓒 ρ G Υ b) w (𝒴 G b τ) := by

  have a := (Ø.1 i).1
  have o := 𝕏 a
  have j := Ἆ i
  have c := 𝒼 b j
  have f := ô n
  have d := Ľ n
  have g := ų ξ o f c d
    ((ο τ a).1 _ f _ c d)
  refine ⟨g, ?_, ?_⟩
  · intro e l
    rw [ê]
    have k := g ▸ Ŵ ð _ _ l
    rw [Ť] at l
    by_contra Η
    have := (𝒲 θ Υ b a k).1 l.2
    exact this.2 ⟨i, rfl, Η⟩
  · have Η := âî (ρ := ρ) (G := G) Υ o
    rw [Ť, 𝒲 θ Υ b a Η, 𝒲 θ Υ b a Η]
    refine ⟨⟨𝕊.1 f _ Η, fun h ↦ d h.2.1⟩, ⟨𝕊.1 c _ Η, fun h ↦ h.2.2 rfl⟩⟩
end

section

variable {ρ : X → X → Prop} (ω : ∀ a b, ρ a b → ρ b a)
  {G : Ó X m} (ξ : ů ρ G) (θ : Ἁ ρ G)
  (ο : àô ρ G) (Υ : Fin m) (x0 : X) {Fn : Ó X m}
  (Φ : Fn ⊆ G \ 𝓒 ρ G Υ x0)
  (Ψ : ∀ x x', x ≠ x' → ¬ ρ x x' → (ŏ (G \ 𝓒 ρ G Υ x0) x x').Nonempty →
    s(x, x') ∉ âã ρ G x0 → ∀ e ∈ ŏ Fn x x', çç (ŏ (G \ 𝓒 ρ G Υ x0) x x') Υ ∉ e)

include ξ θ ο Φ Ψ in

lemma åã {x d : X} (g : x ≠ d) (i : ¬ ρ x d) {e : Á (Fin m)}
    (I : e ∈ ŏ Fn x d) :
    Ŕ ρ G x d ∧ e ∈ ŏ G x d ∧
      (s(x, d) ∈ âã ρ G x0 → e = 𝕢 ρ G Υ (ŏ G x d)) ∧
      (s(x, d) ∉ âã ρ G x0 →
        e = s((ř Υ (ŏ G x d)).2.1, (ř Υ (ŏ G x d)).2.2)) := by

  set l := G \ 𝓒 ρ G Υ x0
  have f : e ∈ ŏ l x d := Ŵ Φ x d I
  have o := Ŵ ð x d f
  by_cases u : s(x, d) ∈ âã ρ G x0
  · have ⟨τ, D, w, J, Ε⟩ := (𝒾 x0).1 u
    obtain ⟨p, n, -⟩ := àõ ξ θ ο Υ x0 D J
    have k : ŏ G x d = ŏ G w (𝒴 G x0 τ) ∧
        ŏ l x d = ŏ l w (𝒴 G x0 τ) := by grind [ŏ, 𝒴]
    have A := 𝕏 (Ø.1 D).1
    have z : š (ŏ G x d) := by rw [k.1, p]; exact A
    refine ⟨⟨g, i, z⟩, o, fun _ ↦ ?_, fun h ↦ absurd u h⟩
    have := n (k.2 ▸ f)
    rw [ê] at this
    rw [k.1, p]; exact this
  · have B : (ŏ l x d).Nonempty := ⟨e, f⟩
    have r := Ψ x d g i B u e I
    by_cases F : š (ŏ l x d)
    · have ⟨a, b, c, y, v, t⟩ := F
      have q : Ŕ ρ l x d := ⟨g, i, ⟨a, b, c, y, v, t⟩⟩
      have j := q.of_sub ð ξ
      rw [(çæ y v t Υ)] at r
      have ⟨O, N, M⟩ := (𝓂 Υ (show š (ŏ G x d) from j ▸ ⟨a, b, c, y, v, t⟩))
      have E := 𝒵 O N y v (M.symm.trans (j.trans t))
      refine ⟨q.mono_of_sub ð ξ, o, fun h ↦ absurd h u, fun _ ↦ ?_⟩
      rw [E.2.1, E.2.2]
      have H := t ▸ f
      simp [ἄ] at H
      rcases H with rfl | rfl | rfl
      · grind
      · rfl
      · grind
    · exfalso
      have C : ů ρ l := ξ.mono ð
      rcases C x d g i with L | K
      · exact r (æä L F Υ e f)
      · grind
include ω ξ θ ο Φ Ψ in

lemma 𝒳 {e : Á (Fin m)} (j : ¬ Œ ρ (Ş Fn e)) :
    ∃ x a, x ∈ Ş Fn e ∧ a ∈ Ş Fn e ∧ x ≠ a ∧ ¬ ρ x a ∧
      Ŕ ρ G x a ∧ e ∈ ŏ G x a ∧ Ş Fn e ⊆ Ś G (ŏ G x a) := by

  simp only [Œ, not_forall] at j
  have ⟨x, B, a, g, b, d⟩ := j
  have E : e ∈ ŏ Fn x a := by rw [Ť]; exact ⟨(ŗ Fn).1 B, (ŗ Fn).1 g⟩
  obtain ⟨A, l, -, -⟩ := åã ξ θ ο Υ x0 Φ Ψ b d E
  have c := Ἂ.2 ⟨x, a, A, rfl⟩
  have ⟨p, f⟩ := A.mem_ker
  refine ⟨x, a, B, g, b, d, A, l, fun v D ↦ ?_⟩
  by_cases q : v = x
  · grind
  by_cases h : v = a
  · grind
  have t : ∀ w, w ∈ Ş Fn e → v ≠ w → ¬ ρ v w → v ∈ Ś G (ŏ G x a) := by
    intro w C r i
    have u : e ∈ ŏ Fn v w := by rw [Ť]; exact ⟨(ŗ Fn).1 D, (ŗ Fn).1 C⟩
    obtain ⟨n, k, -, -⟩ := åã ξ θ ο Υ x0 Φ Ψ r i u
    have o : ŏ G v w ∈ 𝔓 ρ G := Ἂ.2 ⟨v, w, n, rfl⟩
    rw [← (áá θ o c ⟨e, ã.2 ⟨k, l⟩⟩)]; exact n.mem_ker.1
  by_cases z : ρ v x
  · by_cases y : ρ v a
    · exfalso
      exact (ο _ c).2.2 ⟨x, p, a, f, v, b, Ne.symm q, h, ω _ _ z, y⟩
    · grind
  · grind
include ω ξ θ ο Φ Ψ in

lemma åë {e : Á (Fin m)} (u : ¬ Œ ρ (Ş Fn e)) :
    ∃ x c, Ş Fn e = {x, c} ∧ Ŕ ρ G x c ∧ e ∈ ŏ G x c := by

  have ⟨x, c, R, O, l, J, K, o, d⟩ :=
    𝒳 ω ξ θ ο Υ x0 Φ Ψ u
  refine ⟨x, c, ?_, K, o⟩
  set τ := ŏ G x c with h
  have a := Ἂ.2 ⟨x, c, K, rfl⟩
  have Q := (ο τ a).2.1
  have i : ({x, c} : À X) ⊆ Ş Fn e := by grind
  by_contra n
  have v : #({x, c} : À X) < #(Ş Fn e) :=
    card_lt_card (ssubset_of_subset_of_ne i (Ne.symm n))
  rw [card_pair l] at v
  have E : #(Ş Fn e) = 3 := by have := Ú d; omega
  have q := ç d (by omega)
  have j : τ ∈ 𝔒 ρ G := Ø.2 ⟨a, by rw [← q, E]⟩
  set z := 𝒴 G x0 τ
  have N := 𝒼 x0 (Ἆ j)
  have r : 1 < #((Ś G τ).erase z) := by grind
  have ⟨y₁, b₁, y₂, b₂, b⟩ := Ķ.1 r
  have b₁k := ô b₁
  have b₂k := ô b₂
  have f := (ο τ a).1 _ b₁k _ b₂k b
  have p : ŏ G y₁ y₂ = τ := ų ξ (𝕏 a) b₁k b₂k b f
  have F : s(y₁, y₂) ∉ âã ρ G x0 := by
    intro F
    have ⟨σ, M, w, P, Ε⟩ := (𝒾 x0).1 F
    obtain ⟨C, -, -⟩ := àõ ξ θ ο Υ x0 M P
    have L : σ = τ := by
      rw [← C, ← p]
      rcases ý.1 Ε with ⟨I, H⟩ | ⟨I, H⟩
      · grind
      · rw [I, H, 𝕈]
    rcases ý.1 Ε with ⟨-, H⟩ | ⟨I, -⟩
    · grind
    · grind
  have B : e ∈ ŏ Fn y₁ y₂ := by grind [ŏ, Ť, ŗ]
  obtain ⟨-, -, -, D⟩ := åã ξ θ ο Υ x0 Φ Ψ b f B
  have g := D F
  rw [p] at g
  have t := Φ ((ŗ Fn).1 (q ▸ N))
  have A := h ▸ o
  have := ((𝒲 θ Υ x0 a A).1 t).2
  apply this
  refine ⟨j, rfl, ?_⟩
  rw [g]
  exact (åá Υ (𝕏 a)).symm
include ω ξ θ ο Φ Ψ in

lemma áê {τ : Ò m} (r : τ ∈ 𝔓 ρ G) {e : Á (Fin m)}
    (v : e ∈ τ) (h : ¬ Œ ρ (Ş Fn e)) :
    e = s((ř Υ τ).2.1, (ř Υ τ).2.2) ∨
      (τ ∈ 𝔒 ρ G ∧ e = 𝕢 ρ G Υ τ) := by

  obtain ⟨x, d, t, g, a, b, y, i, -⟩ :=
    𝒳 ω ξ θ ο Υ x0 Φ Ψ h
  have f := Ἂ.2 ⟨x, d, y, rfl⟩
  have c := áá θ f r ⟨e, ã.2 ⟨i, v⟩⟩
  have j : e ∈ ŏ Fn x d := by rw [Ť]; exact ⟨(ŗ Fn).1 t, (ŗ Fn).1 g⟩
  obtain ⟨-, -, Η, l⟩ := åã ξ θ ο Υ x0 Φ Ψ a b j
  rw [c] at Η l
  by_cases o : s(x, d) ∈ âã ρ G x0
  · right
    refine ⟨?_, Η o⟩
    have ⟨σ, n, w, u, Ε⟩ := (𝒾 x0).1 o
    obtain ⟨k, -, -⟩ := àõ ξ θ ο Υ x0 n u
    have : σ = τ := by
      rw [← k, ← c]
      rcases ý.1 Ε with ⟨q, p⟩ | ⟨q, p⟩
      · grind
      · rw [q, p, 𝕈]
    rw [← this]; exact n
  · grind
def 𝔻 (ρ : X → X → Prop) (N : Á (Fin m) → À X) (a b c : Fin m) : Prop := #(N s(a, b)) ≤ 1 ∨ #(N s(b, c)) ≤ 1 ∨ #(N s(a, c)) ≤ 1 ∨
    (Œ ρ (N s(a, b)) ∧ Œ ρ (N s(b, c))) ∨
    (Œ ρ (N s(a, b)) ∧ Œ ρ (N s(a, c))) ∨
    (Œ ρ (N s(b, c)) ∧ Œ ρ (N s(a, c)))

omit [Â X] in
lemma 𝓋 {A B : À X} (e : Œ ρ A)
    (d : ¬ ż ρ B) (h : A ⊆ B) : #A ≤ 1 := by
  rw [card_le_one]
  intro u c v b
  by_contra a
  exact d ⟨u, h c, v, h b, a, e u c v b a⟩
lemma äé (Υ : Fin m) (G : Ó X m) (τ : Ò m) :
    𝕢 ρ G Υ τ = if ż ρ (Ş G s((ř Υ τ).1, (ř Υ τ).2.1)) then
      s((ř Υ τ).1, (ř Υ τ).2.1) else s((ř Υ τ).1, (ř Υ τ).2.2) := by aesop
include ω ξ θ ο Φ Ψ in
lemma äô {τ : Ò m} (hτ : τ ∈ 𝔓 ρ G)
    (hU : ¬ (τ ∈ 𝔒 ρ G ∧
      ż ρ (Ş G s((ř Υ τ).1, (ř Υ τ).2.1)) ∧
      ¬ Œ ρ (Ş Fn s((ř Υ τ).1, (ř Υ τ).2.1)))) :
    𝔻 ρ (Ş Fn) (ř Υ τ).1 (ř Υ τ).2.1 (ř Υ τ).2.2 := by

  have ⟨h1, h2, h3⟩ := 𝓂 Υ (𝕏 hτ)
  set a := (ř Υ τ).1
  set b := (ř Υ τ).2.1
  set c := (ř Υ τ).2.2
  have hab : s(a, b) ∈ τ := by rw [h3]; simp [Ŝ]
  have hac : s(a, c) ∈ τ := by rw [h3]; simp [Ŝ]
  have n2 : s(a, c) ≠ s(b, c) := by grind
  have Η := äé (ρ := ρ) Υ G τ
  have st := fun {e} (he : e ∈ τ) (hnc : ¬ Œ ρ (Ş Fn e)) ↦
    áê ω ξ θ ο Υ x0 Φ Ψ hτ he hnc
  unfold 𝔻
  by_cases h3k : τ ∈ 𝔒 ρ G
  · by_cases hcp : ż ρ (Ş G s(a, b))
    · grind
    · rw [if_neg hcp] at Η
      have cab : Œ ρ (Ş Fn s(a, b)) := by grind
      left
      exact 𝓋 cab hcp (𝒩 (Φ.trans ð) _)
  · grind
omit [Â X] [Ã X] in
lemma áë (Υ : Fin m) {τ : Ò m} (h : š τ) :
    s((ř Υ τ).1, (ř Υ τ).2.1) ∈ τ ∧ s((ř Υ τ).2.1, (ř Υ τ).2.2) ∈ τ ∧
      s((ř Υ τ).1, (ř Υ τ).2.2) ∈ τ := by grind [š, ř, Ŝ]
include ω ξ θ ο Φ Ψ in

lemma çô : ∃ χ ⊆ G, #Fn ≤ #χ ∧
    (∀ e, Œ ρ (Ş χ e) ∨ ∃ x x', Ş χ e = {x, x'} ∧ Ŕ ρ G x x' ∧ e ∈ ŏ G x x') ∧
    (∀ τ ∈ 𝔓 ρ G, 𝔻 ρ (Ş χ) (ř Υ τ).1 (ř Υ τ).2.1 (ř Υ τ).2.2) ∧
    (∀ e, (∀ τ ∈ 𝔓 ρ G, e ∉ τ) → Ş χ e = Ş Fn e) := by
  have : Nonempty X := ⟨x0⟩
  let d : Ò m → Á (Ç m) := fun τ ↦ s((ř Υ τ).1, (ř Υ τ).2.1)
  let i := {τ ∈ 𝔒 ρ G | ż ρ (Ş G (d τ)) ∧ ¬ Œ ρ (Ş Fn (d τ))}
  have k : ∀ τ ∈ i, τ ∈ 𝔓 ρ G := fun τ h ↦ (Ø.1 (Ø.1 h).1).1
  have w : ∀ τ ∈ 𝔓 ρ G, d τ ∈ τ := fun τ h ↦ (áë Υ (𝕏 h)).1
  have I : ∀ τ ∈ i, ∀ l ∈ 𝔓 ρ G, d τ ∈ l → τ = l := fun τ h l ς γ ↦
    áá θ (k τ h) ς ⟨d τ, ã.2 ⟨w τ (k τ h), γ⟩⟩
  have n : ∀ τ ∈ i, ∃ B : X × X, B.1 ∈ Ş G (d τ) ∧ B.2 ∈ Ş G (d τ) ∧ B.1 ≠ B.2 ∧ ρ B.1 B.2 :=
    fun τ h ↦ let ⟨u, hu, v, hv, huv, H⟩ := (Ø.1 h).2.1; ⟨(u, v), hu, hv, huv, H⟩
  choose! Y A using n
  let U : Ò m → À X := fun τ ↦ {(Y τ).1, (Y τ).2}
  let j := i.biUnion fun τ ↦ Ş Fn (d τ) ×ˢ {d τ}
  let r := i.biUnion fun τ ↦ U τ ×ˢ {d τ}
  let χ := (Fn \ j) ∪ r
  have O : ∀ τ ∈ i, Ş χ (d τ) = U τ := fun τ f ↦ by
    ext z; simp only [ŗ, χ, Ć, æ, j, r, ë, í, ê]; grind
  have g : ∀ e, (∀ τ ∈ i, e ≠ d τ) → Ş χ e = Ş Fn e := fun e C ↦ by
    ext z; simp only [ŗ, χ, Ć, æ, j, r, ë, í, ê]; grind
  have M : ∀ τ ∈ i, Œ ρ (U τ) := fun τ f a T b S ε ↦ by
    have ⟨_, _, F, H⟩ := A τ f; simp only [U, ñ, ê] at T S
    rcases T with rfl | rfl <;> rcases S with rfl | rfl <;> grind
  refine ⟨χ, ŉ (ð.trans (Φ.trans ð)) (fun ⟨z, e⟩ n ↦ by
    have ⟨τ, f, n⟩ := ë.1 n; rw [í, ê] at n; rcases n with ⟨R, rfl⟩
    have ⟨W, V, _, _⟩ := A τ f; simp only [U, ñ, ê] at R
    rcases R with rfl | rfl; exacts [(ŗ G).1 W, (ŗ G).1 V]), ?_, ?_, ?_, by grind⟩
  · have δ : È (Fn \ j) r := á.2 fun p n o ↦ by
      have ⟨τ, f, o⟩ := ë.1 o; rw [í, ê] at o
      exact (æ.1 n).2 (ë.2 ⟨τ, f, í.2 ⟨(ŗ Fn).2 (o.2 ▸ (æ.1 n).1), ê.2 o.2⟩⟩)
    have K := ø δ
    have W : #Fn ≤ #(Fn \ j) + #j := by grind
    have V : #j ≤ ∑ _τ ∈ i, 2 := é.trans (â fun τ f ↦ by
      rw [Đ, Ĵ, mul_one]; have ⟨x, x', hxx, _, _⟩ := åë ω ξ θ ο Υ x0 Φ Ψ (Ø.1 f).2.2; rw [hxx]; exact card_le_two)
    have σ : #r = ∑ _τ ∈ i, 2 := by
      rw [ļ fun τ f l D F ↦ by
        rw [Function.onFun, á]; intro p n E; rw [í, ê] at n E
        exact F (I τ f l (k l D) (n.2 ▸ E.2 ▸ w l (k l D)))]
      exact ö rfl fun τ f ↦ by rw [Đ, Ĵ, mul_one]; exact card_pair (A τ f).2.2.1
    dsimp [χ]; omega
  · intro e; by_cases C : ∃ τ ∈ i, e = d τ
    · rcases C with ⟨τ, f, rfl⟩; exact Å (O τ f ▸ M τ f)
    · push Not at C; rw [g e C]
      by_cases H : Œ ρ (Ş Fn e); exact Å H; exact Æ (åë ω ξ θ ο Υ x0 Φ Ψ H)
  · intro τ f; have ⟨t1, t2, t3⟩ := 𝓂 Υ (𝕏 f)
    have y : ∀ e ∈ τ, (∀ l ∈ i, e ≠ d l) ∨ τ ∈ i ∧ e = d τ := by grind
    by_cases N : τ ∈ i
    · set a := (ř Υ τ).1; set b := (ř Υ τ).2.1; set c := (ř Υ τ).2.2
      have L : s(a, c) ∈ τ := by rw [t3]; simp [Ŝ]
      have Z : s(a, b) ≠ s(a, c) := by grind
      have α : s(a, c) ≠ s(b, c) := by grind
      have t : ∀ l ∈ i, s(a, c) ≠ d l := by grind
      have Q : Œ ρ (Ş χ s(a, b)) := by grind
      have P : Œ ρ (Ş χ s(a, c)) := by
        rw [g _ t]; by_contra β
        rcases áê ω ξ θ ο Υ x0 Φ Ψ f L β with h | ⟨_, h⟩
        · exact α h
        · have Η := äé (ρ := ρ) Υ G τ; rw [if_pos (Ø.1 N).2.1] at Η; exact Z (Η ▸ h).symm
      exact Æ (Æ (Æ (Æ (Å ⟨Q, P⟩))))
    · have q : ∀ e ∈ τ, Ş χ e = Ş Fn e := fun e C ↦ (y e C).elim (g e) fun ⟨h, _⟩ ↦ absurd h N
      have J := äô ω ξ θ ο Υ x0 Φ Ψ f fun ⟨a, b, c⟩ ↦ N (Ø.2 ⟨a, b, c⟩)
      have ⟨e1, e2, e3⟩ := áë Υ (𝕏 f); unfold 𝔻 at J ⊢; rwa [q _ e1, q _ e2, q _ e3]
end

section

variable {ρ : X → X → Prop}

lemma ãè {F d : Ó X m} (h : d ⊆ F) {q : Á (Fin m)} {w : Fin m}
    (e : æí ρ F q w) : æí ρ d q w := by
  intro u v y Ε k j i a g b f c
  exact e u v y Ε k j i a (Ğ (𝒩 h _) (𝒩 h _) g) b
    (Ğ (𝒩 h _) (𝒩 h _) f) c
lemma æè {F a : Ó X m} (h : a ⊆ F) {u v : Fin m}
    (c : 𝕘 a u v) : 𝕘 F u v := by
  have ⟨y, b⟩ := c
  exact ⟨y, b.trans (Ú (Ğ (𝒩 h _) (𝒩 h _)))⟩
lemma åå {F b : Ó X m} (h : b ⊆ F) :
    ő ρ b ⊆ ő ρ F := by

  intro p a
  simp [ő] at a ⊢
  exact ⟨a.1, a.2.1, fun c ↦ a.2.2 (𝕛 (Ŵ h _ _) c)⟩
lemma 𝕨 {α : Type*} [Â α] [Ã α] (P : α × α → Prop)
    [DecidablePred P] :
    #(((univ : À α).offDiag.filter P).image (fun p ↦ s(p.1, p.2))) ≤
      (Fintype.card α).choose 2 := by
  calc _ ≤ #((Ê : À α).offDiag.image (fun p ↦ s(p.1, p.2))) :=
        Ú (image_subset_image (Ě _ _))
    _ = (Fintype.card α).choose 2 := by
        rw [← ú]
        convert Sym2.card_image_offDiag (Ê : À α) using 3
        rfl

lemma 𝓏 (ω : ∀ a b, ρ a b → ρ b a) {D : ℕ}
    (U : ∀ x, #(ἆ ρ x) ≤ D) (F : Ó X m)
    (N : ∀ p ∈ F, ¬ p.2.IsDiag) (ξ : ů ρ F) (θ : Ἁ ρ F)
    (O : ∀ u v, u ≠ v → 𝕘 F u v → ∃ w, æí ρ F s(u, v) w) (Υ : Fin m) (l : X) :
    ∃ χ ⊆ F, #F ≤ #χ + (Fintype.card X).choose 2 + m.choose 2 +
        9 * (Fintype.card X * #(ő ρ F)) + 10 * (Fintype.card X * D * D) +
        m * (D * #(ő ρ F)) ∧
      (∀ e, Œ ρ (Ş χ e) ∨ ∃ x f, Ş χ e = {x, f} ∧ Ŕ ρ F x f ∧ e ∈ ŏ F x f) ∧
      (∀ x f a b c, Ŕ ρ F x f → a < b → b < c → ŏ F x f = Ŝ a b c → 𝔻 ρ (Ş χ) a b c) := by
  let R := ś ρ F; let J := ŧ ρ R; let G := 𝕪 ρ J
  have g : G ⊆ F := (𝕝 _).trans ((Ž _).trans (Ἄ _))
  have h := ξ.mono g; have i := θ.mono g ξ
  have ο : àô ρ G := fun σ V ↦ by rcases Ἂ.1 V with ⟨p, q, n, rfl⟩; exact åì ω ξ n
  let j := G \ 𝓒 ρ G Υ l; let A := âã ρ G l
  have Q : ∀ x f, s(x, f) ∈ A → #(ŏ j x f) ≤ 1 := fun x f Ε ↦ by
    have ⟨τ, r, w, t, E⟩ := (𝒾 l).1 Ε; have ⟨_, hsub, _⟩ := àõ h i ο Υ l r t
    have : ŏ j x f = ŏ j w (𝒴 G l τ) := by rcases ý.1 E with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact 𝕈 _ _ _
    exact this ▸ (Ú hsub).trans (by simp)
  have k : A ⊆ 𝒻 ρ j := fun q Ε ↦ by
    rcases (𝒾 l).1 Ε with ⟨τ, r, w, t, rfl⟩; have ⟨_, _, Η⟩ := àõ h i ο Υ l r t
    exact (𝓞 ω).2 ⟨Ľ t, (ο _ (Ø.1 r).1).1 _ (ô t) _ (𝒼 l (Ἆ r)) (Ľ t), ⟨_, Η⟩⟩
  have ⟨Fn, hFnF0, hcost, hFnP⟩ := éñ ω j A Υ (fun p W ↦ N p (g (ð W)))
    (fun x f I H ↦ h.mono ð x f I H)
    (fun u v M Z ↦ let ⟨w, t⟩ := O u v M (æè (ð.trans g) Z); ⟨w, ãè (ð.trans g) t⟩) Q m le_rfl
  have Ψ : ∀ x f, x ≠ f → ¬ ρ x f → (ŏ j x f).Nonempty → s(x, f) ∉ A →
      ∀ e ∈ ŏ Fn x f, çç (ŏ j x f) Υ ∉ e := fun x f a b c d ↦ hFnP x f a b c d (çç _ Υ).isLt
  have ⟨χ, hFsG, hFsc, hS, hM, hoff⟩ := çô ω h i ο Υ l hFnF0 Ψ
  refine ⟨χ, hFsG.trans g, ?_, fun e ↦ (hS e).elim Å fun ⟨x, f, I, H, h3⟩ ↦ Æ ⟨x, f, I, H.mono_of_sub g ξ, Ŵ g x f h3⟩, ?_⟩
  · have Μ := äñ (ρ := ρ) F; have Λ := äð ω ξ; have Κ := äï ω U ξ
    rw [show (univ : Ñ m).filter (·.1 < m) = univ by grind, ď, ď] at hcost
    have Ι := éã ω j A Υ; have Δ := éâ (ρ := ρ) j Υ; have Γ := éê U j
    have Α : #(𝒻 ρ j \ A) + #A = #(𝒻 ρ j) := by rw [ù k]; have := Ú k; omega
    have ς : #(𝒻 ρ j) ≤ #(𝒻 ρ J) := Ú ((𝔊 ω (sdiff_subset (s := G))).trans (𝔊 ω (𝕝 (ρ := ρ) J)))
    have ε : #(𝒻 ρ R) ≤ (Fintype.card X).choose 2 := (Ú (𝔊 ω (Ἄ F))).trans (𝕨 _)
    have δ : #(éà j) ≤ m.choose 2 := by simpa [éà, è] using 𝕨 (α := Ç m) (fun p ↦ 𝕘 j p.1 p.2)
    have γ : m * (D * #(ő ρ j)) ≤ m * (D * #(ő ρ F)) := Û m (Û D (Ú (åå ((sdiff_subset (s := G)).trans g))))
    have Ν : #G ≤ #j + #A := çõ h i ο Υ l
    have υ : #F + #(𝒻 ρ J) ≤ #G + #(𝒻 ρ R) + 9 * (Fintype.card X * #(ő ρ F)) + 9 * (Fintype.card X * D * D) := by nlinarith
    omega
  · intro x f a b c β I H r
    by_cases C : Ŝ a b c ∈ 𝔓 ρ G
    · have P := hM _ C; have ⟨t1, t2, t3⟩ := 𝓂 Υ (𝕏 C); have L := 𝒵 t1 t2 I H t3.symm
      rwa [L.1, L.2.1, L.2.2] at P
    · have z : ∀ e ∈ Ŝ a b c, ∀ S ∈ 𝔓 ρ G, e ∉ S := fun e E S K B ↦ by
        rcases Ἂ.1 K with ⟨p, q, n, rfl⟩; have T := n.of_sub g ξ
        have := θ x f p q β (n.mono_of_sub g ξ) ⟨e, ã.2 ⟨r ▸ E, T ▸ B⟩⟩
        exact C (r ▸ this.symm ▸ T ▸ Ἂ.2 ⟨p, q, n, rfl⟩)
      have o : ∀ e ∈ Ŝ a b c, Œ ρ (Ş χ e) := fun e E ↦ by
        rw [hoff e (z e E)]; by_contra Y
        have ⟨y, y', _, _, _, _, hb', B, _⟩ := 𝒳 ω h i ο Υ l hFnF0 Ψ Y
        exact z e E _ (Ἂ.2 ⟨y, y', hb', rfl⟩) B
      exact Æ (Æ (Æ (Å ⟨o _ (by simp [Ŝ]), o _ (by simp [Ŝ])⟩)))
end

end

section

variable {n : ℕ}

lemma ũ (a b c : Fin n) : Ŝ a b c = Ŝ b a c := by grind [Ŝ]
lemma Ũ (a b c : Fin n) : Ŝ a b c = Ŝ a c b := by grind [Ŝ]
lemma àà {a b c : Fin n} (i : a ≠ b) (g : b ≠ c) (h : a ≠ c) :
    š (Ŝ a b c) := by
  rcases Ŀ i with f | f <;> rcases Ŀ g with e | e <;>
    rcases Ŀ h with d | d
  · exact ⟨a, b, c, f, e, rfl⟩
  · omega
  · exact ⟨a, c, b, d, e, Ũ a b c⟩
  · exact ⟨c, a, b, d, f, by rw [Ũ, ũ, Ũ]⟩
  · exact ⟨b, a, c, f, d, ũ a b c⟩
  · exact ⟨b, c, a, e, d, by rw [ũ, Ũ]⟩
  · omega
  · exact ⟨c, b, a, e, f, by rw [ũ, Ũ, ũ]⟩
lemma 𝕙 {e : Á (Fin n)} {a : Fin n} (h : a ∈ e) : ∃ b, e = s(a, b) := by aesop
lemma äî (Υ : Fin n) (S : Ò n) (C : ∀ e ∈ S, ¬ e.IsDiag)
    (g : ∀ e ∈ S, ∀ Z ∈ S, ∃ z, z ∈ e ∧ z ∈ Z) : Ŧ S ∨ š S := by

  rcases S.eq_empty_or_nonempty with T | ⟨Y, j⟩
  · left; exact ⟨Υ, by simp [T]⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := Quot.exists_rep Y
  have O : a ≠ b := fun h ↦ C _ j (by simp [h])
  by_cases P : ∀ e ∈ S, a ∈ e
  · exact Å ⟨a, P⟩
  by_cases N : ∀ e ∈ S, b ∈ e
  · exact Å ⟨b, N⟩
  push Not at P N
  obtain ⟨X, i, o⟩ := P
  obtain ⟨W, r, D⟩ := N
  obtain ⟨F, I, R⟩ := g X i _ j
  have v : F = b := by grind
  subst v
  obtain ⟨c, rfl⟩ := 𝕙 I
  obtain ⟨E, H, Q⟩ := g W r _ j
  have u : E = a := by grind
  subst u
  obtain ⟨d, rfl⟩ := 𝕙 H
  have M : c ≠ E := fun h ↦ o (by simp [h])
  have L : c ≠ F := fun h ↦ C _ i (by simp [h])
  obtain ⟨α, G, t⟩ := g _ i _ r
  simp [Sym2.mem_iff] at G t o D
  have K : c = d := by omega
  subst K
  set a := E
  set b := F
  have B : S ⊆ Ŝ a b c := by
    intro f J
    obtain ⟨⟨p, q⟩, rfl⟩ := Quot.exists_rep f
    obtain ⟨δ, y, m⟩ := g _ J _ j
    obtain ⟨γ, x, l⟩ := g _ J _ i
    obtain ⟨β, w, k⟩ := g _ J _ r
    simp [Sym2.mem_iff] at y m x l w k
    simp [Ŝ]
    rcases m with rfl | rfl <;> rcases l with rfl | rfl <;> rcases k with rfl | rfl <;>
      rcases y with Υ | Υ <;> rcases x with V | V <;> rcases w with U | U <;>
      subst_vars <;> omega
  have A : Ŝ a b c ⊆ S := by grind [Ŝ]
  right
  rw [Subset.antisymm B A]
  exact àà O L.symm M.symm
def ἔ (t : ℕ) (G : Ð n) : Prop :=
  ∀ x y : Fin n, x ≠ y → ∃ v : Fin n, ∀ S : Ñ n, #S = t - 1 → x ∉ S → y ∉ S →
    insert x S ∈ G → insert y S ∈ G → v ∈ S

def 𝕇 (G : Ð n) (A : Ñ n) (e : Á (Fin n)) : Prop :=
  ∃ u v, e = s(u, v) ∧ u ≠ v ∧ u ∉ A ∧ v ∉ A ∧ insert u (insert v A) ∈ G

lemma ἇ {G : Ð n} {A : Ñ n} {u v : Fin n} :
    𝕇 G A s(u, v) ↔ u ≠ v ∧ u ∉ A ∧ v ∉ A ∧ insert u (insert v A) ∈ G := by
  constructor
  · rintro ⟨g, f, e, d, c, b, a⟩
    rcases ý.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · grind
    · exact ⟨d.symm, b, c, by rw [Ĭ]; exact a⟩
  · rintro ⟨d, c, b, a⟩; exact ⟨u, v, rfl, d, c, b, a⟩
def ť (G : Ð n) (B : Ð n) :
    Ó ↥B n :=
  univ.filter (fun p ↦ 𝕇 G p.1.1 p.2)

lemma Ŭ {G : Ð n} {B : Ð n} {A : ↥B}
    {e : Á (Fin n)} : (A, e) ∈ ť G B ↔ 𝕇 G A.1 e := by

  simp [ť]

def ŝ (B : Ð n) (A A' : ↥B) : Prop := (A.1 ∩ A'.1).Nonempty

lemma äë (B : Ð n) : ∀ A a : ↥B, ŝ B A a → ŝ B a A := by
  intro A a h; rw [ŝ, Ņ]; exact h
lemma Ŗ {α : Type*} {X Y : À α} {a : α} (c : a ∈ X) (b : a ∉ Y) :
    X ≠ Y := fun h ↦ b (h ▸ c)
section

variable {t : ℕ} {G : Ð n} {B : Ð n}
  (ht : 4 ≤ t) (hB : ∀ A ∈ B, #A = t - 2)
  (hR : ¬ Õ G) (hL : ἔ t G)

lemma åð : ∀ p ∈ ť G B, ¬ p.2.IsDiag := by
  rintro ⟨A, e⟩ hp
  rw [Ŭ] at hp
  obtain ⟨u, v, rfl, a, -⟩ := hp
  simpa using a
include ht hB hR in
lemma 𝓚 (Υ : Fin n) : ů (ŝ B) (ť G B) := by

  intro x g H D
  have l : x.1 ∩ g.1 = ∅ := by
    rw [← Ċ]; exact D
  have r : x.1.Nonempty := by rw [← î, hB _ x.2]; omega
  have i : g.1.Nonempty := by rw [← î, hB _ g.2]; omega
  apply äî Υ
  · intro e o
    rw [Ť, Ŭ] at o
    obtain ⟨u, v, rfl, y, -⟩ := o.1
    simpa using y
  · intro e o R k
    rw [Ť, Ŭ, Ŭ] at o k
    obtain ⟨u, v, rfl, y, I, L, N⟩ := o.1
    obtain ⟨-, C, K, F⟩ := ἇ.1 o.2
    obtain ⟨w, z, rfl, J, Q, P, O⟩ := k.1
    obtain ⟨-, j, A, M⟩ := ἇ.1 k.2
    by_contra! c
    simp only [Sym2.mem_iff] at c
    have d : u ≠ w := fun h ↦ c u (Å rfl) (Å h)
    have q : u ≠ z := fun h ↦ c u (Å rfl) (Æ h)
    have p : v ≠ w := fun h ↦ c v (Æ rfl) (Å h)
    have f : ∀ a, a ∈ x.1 → a ∉ g.1 := by
      intro a b E
      have : a ∈ x.1 ∩ g.1 := ã.2 ⟨b, E⟩
      rw [l] at this; exact absurd this (notMem_empty _)
    apply hR
    refine ⟨É u (É v x.1), N, É w (É z g.1), M,
      É w (É z x.1), O, É u (É v g.1), F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [á]; intro a b m
      simp only [ñ] at b m
      rcases b with rfl | rfl | b <;> rcases m with h | h | m <;> simp_all
    · rw [á]; intro a b m
      simp only [ñ] at b m
      rcases b with rfl | rfl | b <;> rcases m with h | h | m <;> simp_all
    · grind
    · exact Ŗ (ć u _) (by simp [d, q, C])
    · exact Ŗ (ć w _) (by simp [d.symm, p.symm, j])
    · exact Ŗ (ć u _) (by simp [d, q, I])
    · have ⟨a, b⟩ := r
      refine Ŗ (a := a) (by simp [b]) ?_
      simp only [ñ, not_or]
      exact ⟨fun h ↦ I (h ▸ b), fun h ↦ L (h ▸ b), f a b⟩
    · have ⟨a, b⟩ := i
      refine Ŗ (a := a) (by simp [b]) ?_
      simp only [ñ, not_or]
      exact ⟨fun h ↦ j (h ▸ b), fun h ↦ A (h ▸ b), fun h ↦ f a h b⟩
    · exact Ŗ (ć w _) (by simp [d.symm, p.symm, j])
lemma áã {T : Ò n} (h : š T) {e : Á (Fin n)} (g : e ∈ T) :
    ∃ p q r, p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ e = s(p, q) ∧ T = Ŝ p q r := by
  obtain ⟨a, b, c, f, d, rfl⟩ := h
  simp [ἄ] at g
  rcases g with rfl | rfl | rfl
  · exact ⟨a, b, c, f.ne, d.ne, (f.trans d).ne, rfl, rfl⟩
  · refine ⟨b, c, a, d.ne, (f.trans d).ne', f.ne', rfl, ?_⟩
    rw [Ũ, ũ, Ũ, ũ]
  · exact ⟨a, c, b, (f.trans d).ne, d.ne', f.ne, rfl, Ũ a b c⟩
include ht hB in

lemma 𝔹 {x b : ↥B} (d : ¬ ŝ B x b) {p q r : Fin n} (_hpq : p ≠ q)
    (l : q ≠ r) (m : p ≠ r) (u : ŏ (ť G B) x b = Ŝ p q r) {v : Fin n}
    (o : ∀ S : Ñ n, #S = t - 1 → p ∉ S → q ∉ S → insert p S ∈ G →
      insert q S ∈ G → v ∈ S) : v = r := by

  have c : ∀ e ∈ Ŝ p q r, (x, e) ∈ ť G B ∧ (b, e) ∈ ť G B := by grind [Ŝ, ť, Ť]
  have a : ∀ y : ↥B, (y, s(p, r)) ∈ ť G B → (y, s(q, r)) ∈ ť G B → v ∈ É r y.1 := by grind [ť, Ŭ, ἇ]
  have k : s(p, r) ∈ Ŝ p q r := by simp [Ŝ]
  have j : s(q, r) ∈ Ŝ p q r := by simp [Ŝ]
  have g := a x (c _ k).1 (c _ j).1
  have f := a b (c _ k).2 (c _ j).2
  rw [ñ] at g f
  rcases g with h | h
  · omega
  rcases f with i | i
  · omega
  exact absurd ⟨v, ã.2 ⟨h, i⟩⟩ d
include ht hB hL in
lemma áî : Ἁ (ŝ B) (ť G B) := by
  intro x₁ x₁' x₂ x₂' i h u
  have ⟨e, y⟩ := u
  rw [ã] at y
  obtain ⟨p, q, r, d, m, o, rfl, f⟩ := áã i.2.2 y.1
  have ⟨H, F, E, g, b, c, w, a⟩ := áã h.2.2 y.2
  have ⟨v, k⟩ := hL p q d
  have z := 𝔹 ht hB i.2.1 d m o f k
  rcases ý.1 w with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have l := 𝔹 ht hB h.2.1 d b c a k
    rw [f, a, ← z, ← l]
  · have j : ∀ S : Ñ n, #S = t - 1 → q ∉ S → p ∉ S → É q S ∈ G →
        É p S ∈ G → v ∈ S := fun S i h D C A ↦ k S i D h A C
    rw [f, a, ← z, ← (𝔹 ht hB h.2.1 g b c a j), ũ]
include ht hB hL in
lemma åñ {u v : Fin n} (e : u ≠ v) : ∃ w, æí (ŝ B) (ť G B) s(u, v) w := by
  have ⟨w, x⟩ := hL u v e
  refine ⟨w, ?_⟩
  intro k j y z q p o A m r b l
  rw [ã, ŗ, ŗ, Ŭ, Ŭ, ἇ, ἇ] at m b
  obtain ⟨⟨-, g, d, i⟩, ⟨-, hv1, -, hA2⟩⟩ := m
  obtain ⟨⟨-, f, c, h⟩, ⟨-, hv2, -, hA4⟩⟩ := b
  have a : ∀ X : ↥B, k ∉ X.1 → j ∉ X.1 → y ∉ X.1 → É k (É y X.1) ∈ G →
      É j (É y X.1) ∈ G → w ∈ X.1 := by grind
  exact ⟨w, ã.2 ⟨a A g hv1 d i hA2, a r f hv2 c h hA4⟩⟩
end

def æï (t : ℕ) (G : Ð n) (v v' c : Fin n) : Prop :=
  ∀ S : Ñ n, #S = t - 1 → v ∉ S → v' ∉ S → insert v S ∈ G → insert v' S ∈ G → c ∈ S

section

variable {t : ℕ} {G : Ð n} {B : Ð n}
  (ht : 4 ≤ t) (hB : ∀ A ∈ B, #A = t - 2)
  (Θ : ↥B → Fin (t - 2)) (κ : ∀ A A' : ↥B, Θ A = Θ A' → A = A' ∨ Disjoint A.1 A'.1)
  {χ : Ó ↥B n} (Ω : ∀ p ∈ χ, 𝕇 G p.1.1 p.2)

include κ in

lemma 𝓑 {S : À ↥B} (e : Œ (ŝ B) S) : #S ≤ t - 2 := by

  calc #S ≤ #(Ê : À (Ç (t - 2))) := by
        apply å Θ (fun _ _ ↦ ę.2 (Ý _))
        intro A f d b h
        rcases κ A d h with c | c
        · omega
        · by_contra a
          have := e A f d b a
          exact absurd (ě.1 c) (nonempty_iff_ne_empty.1 this)
    _ = t - 2 := by simp
include κ in

lemma 𝓘 {S : À ↥B} {z : Fin n} (b : ∀ T ∈ S, z ∈ T.1) : #S ≤ t - 2 :=
  𝓑 Θ κ (fun A c d a _ ↦ ⟨z, ã.2 ⟨b A c, b d a⟩⟩)
include κ in

lemma 𝔿 {S₁ S₂ : À ↥B} (l : #S₁ = t - 2) (k : #S₂ = t - 2)
    (b : S₁ ≠ S₂) {c : Fin n} (i : ∀ T ∈ S₁, c ∈ T.1) (e : ∀ T ∈ S₂, c ∈ T.1) : False := by

  have g := 𝓘 Θ κ (S := S₁ ∪ S₂) (z := c) (by
    intro T j; rcases Ć.1 j with h | h
    · grind
    · exact e T h)
  have a : S₁ ⊆ S₁ ∪ S₂ := subset_union_left
  have d := ç a (by omega)
  have f : S₂ ⊆ S₁ := d ▸ subset_union_right
  exact b (ç f (by omega)).symm
include ht hB Ω in

lemma âô {v a w c : Fin n} (b : æï t G v a c) (_hvv' : v ≠ a) {T : ↥B}
    (e : (T, s(v, w)) ∈ χ) (d : (T, s(a, w)) ∈ χ) : c ∈ insert w T.1 := by grind [æï, ἇ]
include ht hB Ω in
lemma ἒ {v b w c : Fin n} (g : æï t G v b c) (a : v ≠ b) {S : À ↥B}
    (f : ∀ T ∈ S, (T, s(v, w)) ∈ χ ∧ (T, s(b, w)) ∈ χ) : c = w ∨ ∀ T ∈ S, c ∈ T.1 := by
  by_cases d : c = w
  · omega
  · right
    intro T e
    have := âô ht hB Ω g a (f T e).1 (f T e).2
    rw [ñ] at this
    exact this.resolve_left d
include ht hB κ Ω in

lemma çñ {v₁ v₂ c : Fin n} (h : æï t G v₁ v₂ c) (g : v₁ ≠ v₂) {w₁ w₂ w₃ : Fin n}
    (p : w₁ ≠ w₂) (o : w₁ ≠ w₃) (m : w₂ ≠ w₃) {S₁ S₂ S₃ : À ↥B}
    (k : #S₁ = t - 2) (j : #S₂ = t - 2) (l : #S₃ = t - 2)
    (a : S₁ ≠ S₂) (f : S₁ ≠ S₃) (e : S₂ ≠ S₃)
    (u : ∀ T ∈ S₁, (T, s(v₁, w₁)) ∈ χ ∧ (T, s(v₂, w₁)) ∈ χ)
    (r : ∀ T ∈ S₂, (T, s(v₁, w₂)) ∈ χ ∧ (T, s(v₂, w₂)) ∈ χ)
    (q : ∀ T ∈ S₃, (T, s(v₁, w₃)) ∈ χ ∧ (T, s(v₂, w₃)) ∈ χ) : False := by
  rcases ἒ ht hB Ω h g u with d | d <;>
  rcases ἒ ht hB Ω h g r with b | b <;>
  rcases ἒ ht hB Ω h g q with i | i
  · omega
  · omega
  · omega
  · exact 𝔿 Θ κ j l e b i
  · omega
  · exact 𝔿 Θ κ k l f d i
  · exact 𝔿 Θ κ k j a d b
  · exact 𝔿 Θ κ k j a d b
include ht hB κ Ω in

lemma äæ {v₁ v₂ c : Fin n} (d : æï t G v₁ v₂ c) (b : v₁ ≠ v₂) {w₁ w₂ : Fin n}
    (g : w₁ ≠ w₂) {S₁ S₂ : À ↥B} (k : #S₁ = t - 2) (j : #S₂ = t - 2)
    (a : S₁ ≠ S₂) (m : ¬ ∀ T ∈ S₂, w₁ ∈ T.1) (l : ¬ ∀ T ∈ S₁, w₂ ∈ T.1)
    (i : ∀ T ∈ S₁, (T, s(v₁, w₁)) ∈ χ ∧ (T, s(v₂, w₁)) ∈ χ)
    (h : ∀ T ∈ S₂, (T, s(v₁, w₂)) ∈ χ ∧ (T, s(v₂, w₂)) ∈ χ) : False := by
  rcases ἒ ht hB Ω d b i with f | f <;>
  rcases ἒ ht hB Ω d b h with e | e
  · omega
  · grind
  · grind
  · exact 𝔿 Θ κ k j a f e
include ht hB κ Ω in

lemma äè (N : ἔ t G) {v l : Fin n} (p : v ≠ l) (o : Ñ n)
    (_hvW : v ∉ o) (_hv'W : l ∉ o) (e : À (À ↥B))
    (k : ∀ S ∈ e, #S = t - 2)
    (d : ∀ w ∈ o, Ş χ s(v, w) ∈ e ∧ Ş χ s(l, w) ∈ e)
    (i : ∀ S ∈ e, ∀ z, (z = v ∨ z = l ∨ z ∈ o) → ¬ ∀ T ∈ S, z ∈ T.1) :
    ∃ S, #o ≤ #{w ∈ o | Ş χ s(v, w) = S ∧ Ş χ s(l, w) = S} + #e * #e := by

  set y := {w ∈ o | Ş χ s(v, w) ≠ Ş χ s(l, w)}
  set L := {w ∈ o | Ş χ s(v, w) = Ş χ s(l, w)}
  have u : #o = #y + #L := by
    rw [add_comm]; exact (ü _).symm
  
  have q : ∀ w ∈ o, ∀ T ∈ Ş χ s(v, w), (T, s(w, v)) ∈ χ := by grind [Ş, ŗ]
  have j : ∀ w ∈ o, ∀ T ∈ Ş χ s(l, w), (T, s(w, l)) ∈ χ := by grind [Ş, ŗ]
  have M : #y ≤ #e * #e := by
    rw [← Đ]
    apply å (fun w ↦ (Ş χ s(v, w), Ş χ s(l, w)))
    · intro w J
      have m := (Ø.1 J).1
      exact ę.2 (í.2 (d w m))
    · intro a Q b P A
      by_contra E
      simp [Prod.mk.injEq] at A
      have f := Ø.1 Q
      have H := Ø.1 P
      have ⟨c, K⟩ := N a b E
      exact äæ ht hB Θ κ Ω K E p (k _ (d a f.1).1)
        (k _ (d a f.1).2) f.2
        (i _ (d a f.1).2 v (Å rfl)) (i _ (d a f.1).1 l (Æ (Å rfl)))
        (fun T r ↦ ⟨q a f.1 T r, q b H.1 T (by rw [← A.1]; exact r)⟩)
        (fun T r ↦ ⟨j a f.1 T r, j b H.1 T (by rw [← A.2]; exact r)⟩)
  rcases L.eq_empty_or_nonempty with O | ⟨x, I⟩
  · refine ⟨∅, ?_⟩
    rw [u, O, card_empty]; omega
  · refine ⟨Ş χ s(v, x), ?_⟩
    have g := Ø.1 I
    have D : L ⊆ o.filter (fun w ↦ Ş χ s(v, w) = Ş χ s(v, x) ∧
        Ş χ s(l, w) = Ş χ s(v, x)) := by
      intro w J
      have m := Ø.1 J
      by_cases F : Ş χ s(v, w) = Ş χ s(v, x)
      · grind
      · exfalso
        have C : w ≠ x := fun h ↦ F (by rw [h])
        have ⟨c, K⟩ := N v l p
        exact äæ ht hB Θ κ Ω K p C (k _ (d w m.1).1)
          (k _ (d x g.1).1) F
          (i _ (d x g.1).1 w (Æ (Æ m.1)))
          (i _ (d w m.1).1 x (Æ (Æ g.1)))
          (fun T r ↦ ⟨(ŗ χ).1 r, (ŗ χ).1 (m.2 ▸ r)⟩)
          (fun T r ↦ ⟨(ŗ χ).1 r, (ŗ χ).1 (g.2 ▸ r)⟩)
    have := Ú D
    omega
include ht hB Ω in

lemma âõ {v d w b c : Fin n} (g : æï t G w b c) (a : w ≠ b) (f : v ≠ d)
    {S : À ↥B}
    (j : ∀ T ∈ S, (T, s(v, w)) ∈ χ ∧ (T, s(d, w)) ∈ χ ∧ (T, s(v, b)) ∈ χ ∧
      (T, s(d, b)) ∈ χ) : ∀ T ∈ S, c ∈ T.1 := by
  intro T i
  have ⟨o, m, l, k⟩ := j T i
  have e := âô ht hB Ω g a (by rw [Ę]; exact o)
    (by rw [Ę]; exact l)
  have h := âô ht hB Ω g a (by rw [Ę]; exact m)
    (by rw [Ę]; exact k)
  rw [ñ] at e h
  rcases e with rfl | e
  · grind
  · omega
include κ in

lemma 𝕌 (A : ↥B) (e : #A.1 = t - 2) :
    #(ἆ (ŝ B) A) ≤ (t - 2) * (t - 2) := by

  calc #(ἆ (ŝ B) A) ≤ #(A.1.attach.biUnion (fun z ↦
        {b : ↥B | z.1 ∈ b.1})) := by
        apply Ú
        intro b a
        simp [ἆ] at a
        have ⟨z, c⟩ := a.2
        rw [ã] at c
        exact ë.2 ⟨⟨z, c.1⟩, mem_attach _ _, Ø.2 ⟨Ý _, c.2⟩⟩
    _ ≤ ∑ z ∈ A.1.attach, #{b : ↥B | z.1 ∈ b.1} :=
        é
    _ ≤ ∑ _z ∈ A.1.attach, (t - 2) := by
        apply â
        intro z _
        exact 𝓘 Θ κ (fun T d ↦ (Ø.1 d).2)
    _ = (t - 2) * (t - 2) := by rw [õ, card_attach, e, ï]
include ht κ in

lemma áñ (a : ∀ e, Œ (ŝ B) (Ş χ e) ∨ #(Ş χ e) ≤ 2) (e : Á (Fin n)) :
    #(Ş χ e) ≤ t - 2 := by
  rcases a e with h | h
  · exact 𝓑 Θ κ h
  · omega
lemma 𝔖 : #((univ : Ò n).filter (fun e ↦ ¬ e.IsDiag)) =
    n.choose 2 := by

  rw [← Fintype.card_subtype, Sym2.card_subtype_not_diag, è]

lemma àê (d : ∀ p ∈ χ, ¬ p.2.IsDiag) (g : ∀ e, #(Ş χ e) ≤ t - 2) :
    #χ + #((univ : Ò n).filter (fun e ↦ ¬ e.IsDiag ∧
      #(Ş χ e) < t - 2)) ≤ (t - 2) * n.choose 2 := by

  have a : #χ = ∑ e : Á (Ç n), #(Ş χ e) := by
    rw [ĥ (f := Prod.snd) (t := Ê) (fun _ _ ↦ Ý _)]
    apply ö rfl
    intro e _
    rw [Ş]
    apply card_bij (fun p _ ↦ p.1)
    · grind
    · grind
    · simp
  have c : ∀ e : Á (Ç n), (Ï e) → #(Ş χ e) = 0 := by simp [Ş]; grind
  rw [a, ā]
  have b : ∀ e : Á (Ç n), #(Ş χ e) +
      (if ¬ (Ï e) ∧ #(Ş χ e) < t - 2 then 1 else 0) ≤
      (t - 2) * (if ¬ (Ï e) then 1 else 0) := by grind
  calc ∑ e : Á (Ç n), #(Ş χ e) +
        ∑ e : Á (Ç n), (if ¬ (Ï e) ∧ #(Ş χ e) < t - 2 then 1 else 0)
      = ∑ e : Á (Ç n), (#(Ş χ e) +
          (if ¬ (Ï e) ∧ #(Ş χ e) < t - 2 then 1 else 0)) := by rw [ď]
    _ ≤ ∑ e : Á (Ç n), (t - 2) * (if ¬ (Ï e) then 1 else 0) := â (fun e _ ↦ b e)
    _ = (t - 2) * n.choose 2 := by
        rw [← ĝ, ← ā, 𝔖]
def 𝓧 (B : Ð n) (t : ℕ) : À (À ↥B) :=
  univ.filter (fun S ↦ #S = t - 2 ∧ Œ (ŝ B) S)

lemma 𝒦 {S : À ↥B} (b : S ∈ 𝓧 B t) {A : ↥B} (d : A ∈ S) :
    S ⊆ insert A (ἆ (ŝ B) A) := by

  intro c a
  by_cases h : c = A
  · grind
  · simp [𝓧] at b
    exact Ŋ (by simp [ἆ, h, b.2 A d c a (Ne.symm h)])
def 𝓖 (χ : Ó ↥B n) (S : À ↥B) : Ò n :=
  univ.filter (fun e ↦ Ş χ e = S)

def ää (χ : Ó ↥B n) (t : ℕ) : À (À ↥B) :=
  (𝓧 B t).filter (fun S ↦ Ŧ (𝓖 χ S))

def 𝓐 (χ : Ó ↥B n) (Υ : Fin n) (S : À ↥B) : Fin n :=
  if h : Ŧ (𝓖 χ S) then h.choose else Υ

def Ř (χ : Ó ↥B n) (Υ : Fin n) (S : À ↥B) :
    Ñ n :=
  univ.filter (fun v ↦ s(𝓐 χ Υ S, v) ∈ 𝓖 χ S)

lemma 𝓝 {S : À ↥B} {e : Á (Fin n)} : e ∈ 𝓖 χ S ↔ Ş χ e = S := by

  simp [𝓖]

lemma 𝔐 (Υ : Fin n) {S : À ↥B} (c : Ŧ (𝓖 χ S)) :
    #(𝓖 χ S) ≤ #(Ř χ Υ S) := by

  have b : ∀ e ∈ 𝓖 χ S, 𝓐 χ Υ S ∈ e := by grind [𝓖, 𝓐]
  calc #(𝓖 χ S) ≤ #((Ř χ Υ S).image (fun v ↦ s(𝓐 χ Υ S, v))) := by
        apply Ú
        intro e a
        obtain ⟨v, rfl⟩ := 𝕙 (b e a)
        exact à.2 ⟨v, by simp [Ř, a], rfl⟩
    _ ≤ _ := ċ
include ht hB κ Ω in

lemma àò (p : ἔ t G) (Υ : Fin n) {v₁ v₂ : Fin n} (l : v₁ ≠ v₂) :
    #((ää χ t).filter (fun S ↦ v₁ ∈ Ř χ Υ S ∧ v₂ ∈ Ř χ Υ S)) ≤ 2 := by

  by_contra! f
  have ⟨S₁, u, S₂, r, S₃, q, e, d, b⟩ := two_lt_card.1 f
  have a : ∀ S ∈ (ää χ t).filter (fun S ↦ v₁ ∈ Ř χ Υ S ∧ v₂ ∈ Ř χ Υ S), #S = t - 2 ∧ (∀ T ∈ S, (T, s(v₁, 𝓐 χ Υ S)) ∈ χ ∧ (T, s(v₂, 𝓐 χ Υ S)) ∈ χ) ∧
      s(𝓐 χ Υ S, v₁) ∈ 𝓖 χ S := by
    intro S g
    simp [ää, 𝓧, Ř] at g
    refine ⟨g.1.1.1, fun T m ↦ ⟨?_, ?_⟩, g.2.1⟩
    · rw [Ę]; exact (ŗ χ).1 ((𝓝.1 g.2.1).symm ▸ m)
    · rw [Ę]; exact (ŗ χ).1 ((𝓝.1 g.2.2).symm ▸ m)
  have ⟨C, y, k⟩ := a S₁ u
  have ⟨A, x, j⟩ := a S₂ r
  have ⟨z, w, i⟩ := a S₃ q
  have h : ∀ {S S'}, s(𝓐 χ Υ S, v₁) ∈ 𝓖 χ S → s(𝓐 χ Υ S', v₁) ∈ 𝓖 χ S' → S ≠ S' →
      𝓐 χ Υ S ≠ 𝓐 χ Υ S' := by grind [𝓐, 𝓖, 𝓝]
  have ⟨c, o⟩ := p v₁ v₂ l
  exact çñ ht hB Θ κ Ω o l (h k j e) (h k i d) (h j i b)
    C A z e d b y x w
include κ in

lemma ãõ (e : 4 ≤ t) (c : ∀ A ∈ B, #A = t - 2) :
    #(𝓧 B t) ≤ #(univ : À ↥B) * 2 ^ ((t - 2) * (t - 2) + 1) := by

  calc #(𝓧 B t) ≤ #((Ê : À ↥B).biUnion
        (fun A ↦ (É A (ἆ (ŝ B) A)).powerset)) := by
        apply Ú
        intro S b
        have a : S.Nonempty := by
          rw [← î, (Ø.1 b).2.1]; omega
        have ⟨A, d⟩ := a
        exact ë.2 ⟨A, Ý _, mem_powerset.2 (𝒦 b d)⟩
    _ ≤ ∑ A : ↥B, (É A (ἆ (ŝ B) A)).powerset.card := é
    _ ≤ ∑ _A : ↥B, 2 ^ ((t - 2) * (t - 2) + 1) := by
        apply â
        intro A _
        rw [card_powerset]
        apply Ĕ (by norm_num)
        exact (card_insert_le _ _).trans (by
          have := 𝕌 Θ κ A (c A.1 A.2); omega)
    _ = _ := by rw [õ, ï]
include ht hB κ Ω in

lemma æô (e : ἔ t G) (Υ : Fin n) :
    (∑ S ∈ ää χ t, #(Ř χ Υ S)) ^ 2 ≤ #(ää χ t) * (2 * (n * n) + #(ää χ t) * n) := by

  set J := ää χ t
  have c : ∀ S, #(Ř χ Υ S) ^ 2 = #((Ř χ Υ S).offDiag) + #(Ř χ Υ S) := by
    intro S; rw [offDiag_card, sq]; have := Nat.le_mul_self #(Ř χ Υ S); omega
  have b : ∑ S ∈ J, #((Ř χ Υ S).offDiag) ≤ 2 * (n * n) := by
    have g : ∑ S ∈ J, #((Ř χ Υ S).offDiag) =
        ∑ p ∈ (Ê : Ñ n).offDiag, #{S ∈ J | p.1 ∈ Ř χ Υ S ∧ p.2 ∈ Ř χ Υ S} := by
      have : ∀ S ∈ J, #((Ř χ Υ S).offDiag) = ∑ p ∈ (Ê : Ñ n).offDiag,
          if p.1 ∈ Ř χ Υ S ∧ p.2 ∈ Ř χ Υ S then 1 else 0 := by
        intro S _
        rw [← ā]
        congr 1
        ext p
        simp
        tauto
      rw [ö rfl this, Ī]
      apply ö rfl
      intro p _
      rw [ā]
    rw [g]
    calc _ ≤ ∑ _p ∈ (Ê : Ñ n).offDiag, 2 := by
          apply â
          intro p d
          exact àò ht hB Θ κ Ω e Υ (Ă.1 d).2.2
      _ ≤ 2 * (n * n) := by
          rw [õ, ï, offDiag_card, ú, è, Č]
          exact Û _ (ġ _ _)
  have a : ∑ S ∈ J, #(Ř χ Υ S) ≤ #J * n := by
    calc _ ≤ ∑ _S ∈ J, n := â (fun S _ ↦
          (Ú (ò _)).trans (by simp))
      _ = #J * n := by rw [õ, ï]
  calc _ ≤ #J * ∑ S ∈ J, #(Ř χ Υ S) ^ 2 := (sq_sum_le_card_mul_sum_sq (s := J) (f := fun S ↦ #(Ř χ Υ S)))
    _ = #J * (∑ S ∈ J, #((Ř χ Υ S).offDiag) + ∑ S ∈ J, #(Ř χ Υ S)) := by
        rw [ö rfl (fun S _ ↦ c S), ď]
    _ ≤ _ := Û _ (Ŏ b a)
def 𝔑 (χ : Ó ↥B n) (t : ℕ) : À (À ↥B) :=
  (𝓧 B t).filter (fun S ↦ ¬ Ŧ (𝓖 χ S))

def 𝔽 (χ : Ó ↥B n) (t : ℕ) : Ñ n :=
  univ.filter (fun z ↦ ∃ S ∈ 𝔑 χ t, ∀ T ∈ S, z ∈ T.1)

include ht hB κ in

lemma æé {H : Ó ↥B n} (a : χ ⊆ H) :
    #(𝔑 χ t) ≤ #(ő (ŝ B) H) * 2 ^ ((t - 2) * (t - 2) + 1) := by

  have f : ∀ S ∈ 𝔑 χ t, ∃ p ∈ ő (ŝ B) H, S ∈ (É p.1 (ἆ (ŝ B) p.1)).powerset := by
    intro S b
    simp [𝔑] at b
    have m : 1 < #S := by rw [(Ø.1 b.1).2.1]; omega
    have ⟨A, j, k, d, c⟩ := Ķ.1 m
    refine ⟨(A, k), ?_, mem_powerset.2 (𝒦 b.1 j)⟩
    simp [ő]
    refine ⟨c, (Ø.1 b.1).2.2 A j k d c, fun g ↦ b.2 ?_⟩
    refine 𝕛 (fun e h ↦ ?_) g
    rw [𝓝] at h
    rw [Ť]
    exact ⟨a ((ŗ χ).1 (h ▸ j)), a ((ŗ χ).1 (h ▸ d))⟩
  calc #(𝔑 χ t) ≤ #((ő (ŝ B) H).biUnion
        (fun p ↦ (É p.1 (ἆ (ŝ B) p.1)).powerset)) := by
        apply Ú
        intro S b
        have ⟨p, l, i⟩ := f S b
        exact ë.2 ⟨p, l, i⟩
    _ ≤ ∑ p ∈ ő (ŝ B) H, (É p.1 (ἆ (ŝ B) p.1)).powerset.card := é
    _ ≤ ∑ _p ∈ ő (ŝ B) H, 2 ^ ((t - 2) * (t - 2) + 1) := by
        apply â
        intro p _
        rw [card_powerset]
        apply Ĕ (by norm_num)
        exact (card_insert_le _ _).trans (by
          have := 𝕌 Θ κ p.1 (hB p.1.1 p.1.2); omega)
    _ = _ := by rw [õ, ï]
include ht hB in
lemma åê : #(𝔽 χ t) ≤ #(𝔑 χ t) * (t - 2) := by

  calc #(𝔽 χ t) ≤ #((𝔑 χ t).biUnion (fun S ↦
        if h : S.Nonempty then h.choose.1 else ∅)) := by
        apply Ú
        intro z b
        simp only [𝔽, Ø, Ý, ä] at b
        have ⟨S, c, b⟩ := b
        have a : S.Nonempty := by
          rw [← î]
          have := (Ø.1 (Ø.1 c).1).2.1
          omega
        exact ë.2 ⟨S, c, by rw [dif_pos a]; exact b _ a.choose_spec⟩
    _ ≤ ∑ S ∈ 𝔑 χ t, #(if h : S.Nonempty then h.choose.1 else ∅) := é
    _ ≤ ∑ _S ∈ 𝔑 χ t, (t - 2) := by
        apply â
        intro S _
        split_ifs with h
        · grind
        · simp
    _ = _ := by rw [õ, ï]
def æë (χ : Ó ↥B n) (t : ℕ) : Ò n :=
  univ.filter (fun e ↦ #(Ş χ e) = t - 2)

def èõ (χ : Ó ↥B n) (t : ℕ) : Ò n :=
  (æë χ t).filter (fun e ↦ ¬ Œ (ŝ B) (Ş χ e))

def àã (χ : Ó ↥B n) (H : Ó ↥B n) (t : ℕ) :
    Ò n :=
  (èõ χ t).filter (fun e ↦ ∀ x x', Ŕ (ŝ B) H x x' → e ∈ ŏ H x x' →
    ∀ f ∈ ŏ H x x', f ≠ e → Œ (ŝ B) (Ş χ f))

def åè (χ : Ó ↥B n) : Ò n :=
  univ.filter (fun e ↦ ¬ e.IsDiag ∧ #(Ş χ e) ≤ 1)

def 𝔺 (H : Ó ↥B n) (f : Á (Fin n)) :
    Ò n :=
  univ.filter (fun e ↦ ∃ x x', Ŕ (ŝ B) H x x' ∧ f ∈ ŏ H x x' ∧ e ∈ ŏ H x x')

lemma ãå {H : Ó ↥B n} (θ : Ἁ (ŝ B) H) (f : Á (Fin n)) :
    #(𝔺 H f) ≤ 3 := by

  rcases (𝔺 H f).eq_empty_or_nonempty with a | ⟨l, b⟩
  · grind
  simp only [𝔺, Ø, Ý, ä] at b
  obtain ⟨h, d, c, g, -⟩ := b
  calc #(𝔺 H f) ≤ #(ŏ H h d) := by
        apply Ú
        intro e a
        simp only [𝔺, Ø, Ý, ä] at a
        have ⟨x, k, j, i, a⟩ := a
        rw [θ _ _ _ _ j c ⟨f, ã.2 ⟨i, g⟩⟩] at a
        exact a
    _ = 3 := c.2.2.card_eq
def 𝒢 (χ H : Ó ↥B n) : Prop :=
  ∀ e, Œ (ŝ B) (Ş χ e) ∨
    ∃ x x', Ş χ e = {x, x'} ∧ Ŕ (ŝ B) H x x' ∧ e ∈ ŏ H x x'

def çê (χ H : Ó ↥B n) : Prop :=
  ∀ x x' a b c, Ŕ (ŝ B) H x x' → a < b → b < c → ŏ H x x' = Ŝ a b c →
    𝔻 (ŝ B) (Ş χ) a b c

lemma æî {H : Ó ↥B n} (b : 𝒢 χ H) {e : Á (Fin n)}
    (a : e ∈ èõ χ t) : ∃ x x', Ŕ (ŝ B) H x x' ∧ e ∈ ŏ H x x' := by grind [𝒢, èõ, Ŕ, ŝ, ŏ]
lemma èè {H : Ó ↥B n} (θ : Ἁ (ŝ B) H) (_hS : 𝒢 χ H)
    (F : çê χ H) : #(èõ χ t \ àã χ H t) ≤ 3 * #(åè χ) := by

  have k : èõ χ t \ àã χ H t ⊆ (åè χ).biUnion (𝔺 H) := by
    intro e E
    rw [æ] at E
    have ⟨q, p⟩ := E
    simp only [àã, Ø, not_and, not_forall, exists_prop] at p
    have ⟨x, D, C, i, f, A, z, j⟩ := p q
    have d := (Ø.1 q).2
    have ⟨a, b, c, J, I, r⟩ := C.2.2
    have l := F x D a b c C J I r
    rw [r] at i A
    simp only [ἄ] at i A
    have m : ∃ g ∈ Ŝ a b c, #(Ş χ g) ≤ 1 := by
      unfold 𝔻 at l
      rcases l with h | h | h | ⟨v, u⟩ | ⟨v, u⟩ | ⟨v, u⟩
      · exact ⟨_, by simp [Ŝ], h⟩
      · exact ⟨_, by simp [Ŝ], h⟩
      · exact ⟨_, by simp [Ŝ], h⟩
      all_goals exfalso
      all_goals rcases i with rfl | rfl | rfl <;> rcases A with rfl | rfl | rfl <;>
        first | exact z rfl | exact d v | exact d u | exact j v | exact j u
    have ⟨g, y, w⟩ := m
    have o : ¬ (Ï g) := by
      simp only [ἄ] at y
      rcases y with rfl | rfl | rfl <;> simp <;> omega
    refine ë.2 ⟨g, by simp [åè, o, w], ?_⟩
    simp only [𝔺, Ø, Ý, ä]
    refine ⟨x, D, C, r ▸ y, ?_⟩
    rw [r]; simp only [ἄ]; exact i
  calc _ ≤ #((åè χ).biUnion (𝔺 H)) := Ú k
    _ ≤ ∑ f ∈ åè χ, #(𝔺 H f) := é
    _ ≤ ∑ _f ∈ åè χ, 3 := â (fun f _ ↦ ãå θ f)
    _ = 3 * #(åè χ) := by rw [õ, ï, Č]
lemma 𝔔 {H : Ó ↥B n} {x a : ↥B} (g : Ŕ (ŝ B) H x a)
    {v u : Fin n} (f : s(v, u) ∈ ŏ H x a) :
    ∃ w, w ≠ v ∧ w ≠ u ∧ ŏ H x a = Ŝ v u w := by
  have ⟨p, q, r, e, b, c, d, h⟩ := áã g.2.2 f
  rcases ý.1 d with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · grind
  · exact ⟨r, b.symm, c.symm, by rw [h, ũ]⟩
lemma Ἃ {v u w : Fin n} : s(v, u) ∈ Ŝ v u w ∧ s(v, w) ∈ Ŝ v u w ∧
    s(u, w) ∈ Ŝ v u w := by
  simp [Ŝ]

include ht Ω in

lemma èç {H : Ó ↥B n} (θ : Ἁ (ŝ B) H) (W : 𝒢 χ H)
    (v : Fin n) : 2 * #((univ : Ñ n).filter (fun u ↦ s(v, u) ∈ àã χ H t)) ≤ n := by

  set E := (univ : Ñ n).filter (fun u ↦ s(v, u) ∈ àã χ H t)
  have T : ∀ u ∈ E, ∃ w, w ∉ E ∧ w ≠ v ∧ ∃ x g, Ŕ (ŝ B) H x g ∧
      ŏ H x g = Ŝ v u w := by
    intro u A
    have a := (Ø.1 A).2
    have ⟨x, g, J, k⟩ := æî W ((Ø.1 a).1)
    have ⟨w, q, r, L⟩ := 𝔔 J k
    refine ⟨w, fun y ↦ ?_, q, x, g, J, L⟩
    have d := (Ø.1 a).2 x g J k (s(v, w)) (L ▸ Ἃ.2.1)
      (fun h ↦ r (Ħ.1 h))
    have := (Ø.1 (Ø.1 (Ø.1 y).2).1).2
    exact this d
  rcases E.eq_empty_or_nonempty with α | ⟨Y, U⟩
  · grind
  have : Nonempty (Ç n) := ⟨v⟩
  choose! f D using T
  have j : Set.InjOn f E := by
    intro K N Q M F
    obtain ⟨-, -, P, p, l, o⟩ := D K N
    obtain ⟨-, -, X, O, I, m⟩ := D Q M
    have b := θ _ _ _ _ l I
      ⟨s(v, f K), ã.2 ⟨o ▸ Ἃ.2.1, F ▸ m ▸ Ἃ.2.1⟩⟩
    by_contra C
    have := (Ø.1 ((Ø.1 N).2)).2 P p l (o ▸ Ἃ.1) _ (b ▸ m ▸ Ἃ.1)
      (fun h ↦ C (Ħ.1 h).symm)
    exact (Ø.1 (Ø.1 (Ø.1 M).2).1).2 this
  have c : Disjoint E (E.image f) := by
    rw [á]
    intro u A a
    obtain ⟨R, i, rfl⟩ := à.1 a
    exact (D R i).1 A
  have z : v ∉ E ∪ E.image f := by
    rw [Ć, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have Z : #(Ş χ s(v, v)) = t - 2 :=
        (Ø.1 (Ø.1 (Ø.1 (Ø.1 h).2).1).1).2
      have V : #(Ş χ s(v, v)) = 0 := by
        rw [Ļ, eq_empty_iff_forall_notMem]
        intro x S
        exact (ἇ.1 (Ω _ ((ŗ χ).1 S))).1 rfl
      omega
    · grind
  have e : #(E ∪ E.image f) + 1 ≤ n := by
    have := Ú (ò (insert v (E ∪ E.image f)))
    rw [ģ z, ú, è] at this
    exact this
  rw [ø c, Ĩ j] at e
  omega
lemma æà (A a C : Ñ n) :
    #A + #a + #C ≤ #(A ∩ a) + #(A ∩ C) + #(a ∩ C) + n := by

  have e := Ē A a
  have d := Ē (A ∪ a) C
  have c : #((A ∪ a) ∩ C) ≤ #(A ∩ C) + #(a ∩ C) := by
    rw [union_inter_distrib_right]; exact Ā _ _
  have b : #((A ∪ a) ∪ C) ≤ n := (Ú (ò _)).trans (by simp)
  omega
include ht hB κ Ω in

lemma 𝕍 (Q : ἔ t G) (Υ : Fin n) (Y : ¬ Õ G)
    {H : Ó ↥B n} (K : H ⊆ ť G B) {x l : ↥B}
    (P : Ŕ (ŝ B) H x l) {p q r : Fin n} (c : p ≠ q) (u : q ≠ r) (A : p ≠ r)
    (W : ŏ H x l = Ŝ p q r) (β : p ∉ 𝔽 χ t) (Ε : q ∉ 𝔽 χ t) (V : r ∉ 𝔽 χ t)
    (d : Fin n → Ñ n)
    (b : ∀ v w, w ∈ d v → Ş χ s(v, w) ∈ 𝔑 χ t ∧ w ∉ 𝔽 χ t ∧ w ≠ v)
    (O : #(𝔑 χ t) * #(𝔑 χ t) + 2 ≤ #(d p ∩ d q)) : False := by

  have J : ∀ S ∈ 𝔑 χ t, #S = t - 2 := fun S I ↦ (Ø.1 (Ø.1 I).1).2.1
  have k : ∀ z, z ∉ 𝔽 χ t → ∀ S ∈ 𝔑 χ t, ¬ ∀ T ∈ S, z ∈ T.1 := by grind [𝔽, 𝔑]
  have C : p ∉ d p ∩ d q := fun h ↦ (b p p (ã.1 h).1).2.2 rfl
  have y : q ∉ d p ∩ d q := fun h ↦ (b q q (ã.1 h).2).2.2 rfl
  have ⟨S, X⟩ := äè ht hB Θ κ Ω Q c (d p ∩ d q) C y (𝔑 χ t) J
    (fun w N ↦ ⟨(b p w (ã.1 N).1).1, (b q w (ã.1 N).2).1⟩)
    (fun S I z m ↦ by
      rcases m with rfl | rfl | m
      · grind
      · grind
      · exact k _ (b p z (ã.1 m).1).2.1 S I)
  set α := (d p ∩ d q).filter (fun w ↦ Ş χ s(p, w) = S ∧ Ş χ s(q, w) = S)
  have ⟨L, g, U, o, M⟩ := Ķ.1 (show 1 < #α by omega)
  have e := (Ø.1 g).2
  have i := (Ø.1 o).2
  have F := e.1 ▸ (b p L (ã.1 (Ø.1 g).1).1).1
  have a : ∀ w, Ş χ s(p, w) = S → Ş χ s(q, w) = S →
      ∀ T ∈ S, (T, s(p, w)) ∈ χ ∧ (T, s(q, w)) ∈ χ := by grind [Ş, ŗ]
  have ⟨R, f⟩ := Q p q c
  have D : ∀ T ∈ S, R ∈ T.1 := by
    rcases ἒ ht hB Ω f c (a L e.1 e.2) with h | h
    · rcases ἒ ht hB Ω f c (a U i.1 i.2) with Z | Z
      · omega
      · omega
    · omega
  have j : R ∈ 𝔽 χ t := Ø.2 ⟨Ý _, S, F, D⟩
  have E : ŏ (ť G B) x l = Ŝ p q r := by
    rw [P.of_sub K (𝓚 ht hB Y Υ)]; exact W
  have := 𝔹 ht hB P.2.1 c u A E f
  exact V (this ▸ j)
include ht hB κ Ω in

lemma ãð (y : ἔ t G) (Υ : Fin n) (u : ¬ Õ G)
    {H : Ó ↥B n} (l : H ⊆ ť G B) {x m : ↥B}
    (p : Ŕ (ŝ B) H x m) {a b c : Fin n} (j : a ≠ b) (f : b ≠ c) (i : a ≠ c)
    (r : ŏ H x m = Ŝ a b c) (q : a ∉ 𝔽 χ t) (g : b ∉ 𝔽 χ t) (o : c ∉ 𝔽 χ t)
    (d : Fin n → Ñ n)
    (k : ∀ v w, w ∈ d v → Ş χ s(v, w) ∈ 𝔑 χ t ∧ w ∉ 𝔽 χ t ∧ w ≠ v)
    (A : 9 * n ≤ 8 * (#(d a) + #(d b) + #(d c)))
    (D : 24 * (#(𝔑 χ t) * #(𝔑 χ t) + 2) ≤ n) : False := by
  have C := æà (d a) (d b) (d c)
  have e : 24 * (#(𝔑 χ t) * #(𝔑 χ t) + 2) ≤
      24 * max #(d a ∩ d b) (max #(d a ∩ d c) #(d b ∩ d c)) := by omega
  rcases le_total (max #(d a ∩ d c) #(d b ∩ d c)) #(d a ∩ d b) with h | h
  · rw [max_eq_left h] at e
    exact 𝕍 ht hB Θ κ Ω y Υ u l p j f i r q g o d k
      (by omega)
  · rw [max_eq_right h] at e
    rcases le_total #(d b ∩ d c) #(d a ∩ d c) with z | z
    · rw [max_eq_left z] at e
      exact 𝕍 ht hB Θ κ Ω y Υ u l p i f.symm j hT' q o g
        d k (by omega)
    · rw [max_eq_right z] at e
      exact 𝕍 ht hB Θ κ Ω y Υ u l p f i.symm j.symm hT'' g o q
        d k (by omega)
  where
    hT' : ŏ H x m = Ŝ a c b := by rw [r, Ũ]
    hT'' : ŏ H x m = Ŝ b c a := by rw [r, ũ, Ũ]
lemma çã {H : Ó ↥B n} (θ : Ἁ (ŝ B) H) (R : 𝒢 χ H)
    (V : Ñ n)
    (Y : ∀ x e a b c, Ŕ (ŝ B) H x e → ŏ H x e = Ŝ a b c → a ∈ V → b ∈ V →
      c ∈ V → False)
    {v : Fin n} (X : v ∈ V) :
    #((univ : Ñ n).filter (fun u ↦ s(v, u) ∈ àã χ H t)) ≤ #(univ \ V) := by

  set E := (Ê : Ñ n).filter (fun u ↦ s(v, u) ∈ àã χ H t)
  have O : ∀ u ∈ E, ∃ z, z ∉ V ∧ ∃ x e w, Ŕ (ŝ B) H x e ∧
      ŏ H x e = Ŝ v u w ∧ (z = u ∨ z = w) := by
    intro u q
    have ⟨x, e, Q, A⟩ := æî R (Ø.1 ((Ø.1 q).2)).1
    obtain ⟨w, -, -, Z⟩ := 𝔔 Q A
    by_cases P : u ∈ V
    · grind
    · grind
  rcases E.eq_empty_or_nonempty with α | ⟨W, -⟩
  · grind
  have : Nonempty (Ç n) := ⟨v⟩
  choose! f y using O
  calc #E ≤ #(Ê \ V) := by
        apply å f
        · intro u q
          exact ę.2 (æ.2 ⟨Ý _, (y u q).1⟩)
        · intro p J F I C
          have ⟨N, o, d, U, j, l, i⟩ := y p J
          obtain ⟨-, K, m, T, D, k, g⟩ := y F I
          have M : s(v, f p) ∈ ŏ H o d := by
            rw [l]; rcases i with h | h <;> rw [h] <;> simp [Ŝ]
          have L : s(v, f p) ∈ ŏ H K m := by
            rw [k, C]; rcases g with h | h <;> rw [h] <;> simp [Ŝ]
          by_contra r
          have S : s(v, F) ∈ ŏ H o d := by rw [(θ _ _ _ _ j D ⟨_, ã.2 ⟨M, L⟩⟩), k]; simp [Ŝ]
          have := (Ø.1 ((Ø.1 J).2)).2 o d j (by rw [l]; simp [Ŝ]) _ S
            (fun h ↦ r (Ħ.1 h).symm)
          exact (Ø.1 (Ø.1 (Ø.1 I).2).1).2 this
    _ = _ := rfl
lemma âò (Q : Ò n) (i : ∀ e ∈ Q, ¬ e.IsDiag) :
    ∑ v : Fin n, #((univ : Ñ n).filter (fun u ↦ s(v, u) ∈ Q)) = 2 * #Q := by

  have j : ∑ v : Ç n, #((Ê : Ñ n).filter (fun u ↦ s(v, u) ∈ Q)) = #((Ê : À (Ç n × Ç n)).filter (fun p ↦ s(p.1, p.2) ∈ Q)) := by
    rw [ĥ (f := Prod.fst) (t := Ê) (fun _ _ ↦ Ý _)]
    apply ö rfl
    intro v _
    apply card_bij (fun u _ ↦ (v, u))
    · simp
    · simp
    · grind
  rw [j, ĥ
    (s := (Ê : À (Ç n × Ç n)).filter (fun p ↦ s(p.1, p.2) ∈ Q))
    (f := fun p : Ç n × Ç n ↦ s(p.1, p.2)) (t := Q) (fun p d ↦ (Ø.1 d).2)]
  rw [Č, ← ï, ← õ]
  apply ö rfl
  intro e g
  obtain ⟨⟨a, b⟩, rfl⟩ := Quot.exists_rep e
  have c : a ≠ b := fun h ↦ i _ g (by simp [h])
  have : ((Ê : À (Ç n × Ç n)).filter (fun p ↦ s(p.1, p.2) ∈ Q)).filter
      (fun p ↦ s(p.1, p.2) = Quot.mk _ (a, b)) = {(a, b), (b, a)} := by grind
  rw [this, card_pair (by simp [c])]
include ht hB κ Ω in

lemma èï (hL : ἔ t G) (Υ : Fin n) (hR : ¬ Õ G)
    {H : Ó ↥B n} (_hFsH : χ ⊆ H) (Κ : H ⊆ ť G B)
    (θ : Ἁ (ŝ B) H) (y : 𝒢 χ H) (hM : çê χ H) (α : ℕ)
    (hdens : (t - 2) * n.choose 2 ≤ #χ + α)
    (σ : 24 * (#(𝔑 χ t) * #(𝔑 χ t) + 2) ≤ n)
    (hV3 : 16 * (4 * α + (∑ S ∈ ää χ t, #(Ř χ Υ S)) + #(𝔽 χ t) * n) +
      (n - 8) * #(𝔽 χ t) + 3 * (n - 8) ≤ (n - 8) * n) :
    ∃ S : À ↥B, ∃ v v' : Fin n, ∃ W : Ñ n, ∃ x m : ℕ,
      v ≠ v' ∧ v ∉ W ∧ v' ∉ W ∧ (∀ w ∈ W, Ş χ s(v, w) = S ∧ Ş χ s(v', w) = S) ∧
      (W.Nonempty → S ∈ 𝓧 B t) ∧ n ≤ #W + #(𝔑 χ t) * #(𝔑 χ t) + 2 + 2 * m + 2 * x ∧
      (n - x - 1) * m ≤ 2 * (4 * α + (∑ S ∈ ää χ t, #(Ř χ Υ S)) + #(𝔽 χ t) * n) ∧
      (n - 8) * x ≤ 16 * (4 * α + (∑ S ∈ ää χ t, #(Ř χ Υ S)) + #(𝔽 χ t) * n) + (n - 8) * #(𝔽 χ t) := by
  let Λ := ∑ S ∈ ää χ t, #(Ř χ Υ S); let b := #(𝔽 χ t); let j2 := #(𝔑 χ t); let j := 4 * α + Λ + b * n
  have ς : ∀ p ∈ χ, ¬ p.2.IsDiag := fun ⟨_, _⟩ hp ↦ by rcases Ω _ hp with ⟨_, _, rfl, h, _⟩; simpa using h
  have τ := áñ ht Θ κ fun e ↦ (y e).elim Å fun ⟨_, _, h, _, _⟩ ↦ Æ (h ▸ card_le_two)
  have hNM := àê ς τ
  let Z := (univ : Ò n).filter fun e ↦ ¬ e.IsDiag ∧ #(Ş χ e) < t - 2
  have hG0a := èè θ y hM (t := t)
  have hLowc : #(åè χ) ≤ #Z := Ú fun e r ↦ by simp only [åè, Z, Ø, Ý, ä] at r ⊢; exact ⟨r.1, by omega⟩
  have i : ∀ e ∈ æë χ t, ¬ e.IsDiag := fun e r Α ↦ by
    have Y := (Ø.1 r).2
    have : #(Ş χ e) = 0 := Ļ.2 (eq_empty_iff_forall_notMem.2 fun x hx ↦ ς _ ((ŗ χ).1 hx) Α)
    omega
  let X := {e ∈ æë χ t | Ş χ e ∈ 𝔑 χ t ∧ ∀ z ∈ e, z ∉ 𝔽 χ t}
  let Ρ := {e ∈ àã χ H t | ∀ z ∈ e, z ∉ 𝔽 χ t}
  let Q := X ∪ Ρ
  have M : ∀ e ∈ Q, ¬ e.IsDiag := fun e r ↦ (Ć.1 r).elim (fun h ↦ i e (Ø.1 h).1) (fun h ↦ i e (Ø.1 (Ø.1 (Ø.1 h).1).1).1)
  let Ο := (univ : Ò n).filter fun e ↦ ¬ e.IsDiag
  let G1 := {e ∈ æë χ t | Ş χ e ∈ ää χ t}
  let Tc := (𝔽 χ t).biUnion fun z ↦ (univ : Ñ n).image fun u ↦ s(z, u)
  have Γ : Ο ⊆ Z ∪ G1 ∪ (èõ χ t \ àã χ H t) ∪ Tc ∪ Q := fun e r ↦ by
    have υ := (Ø.1 r).2
    by_cases hlt : #(Ş χ e) < t - 2; · simp [Z, υ, hlt]
    have F : e ∈ æë χ t := Ø.2 ⟨Ý _, by have := τ e; omega⟩
    by_cases E : ∃ z ∈ e, z ∈ 𝔽 χ t
    · have ⟨z, β, hzB⟩ := E; rcases 𝕙 β with ⟨u, rfl⟩; simp only [Ć]; exact Å (Æ (ë.2 ⟨z, hzB, à.2 ⟨u, Ý _, rfl⟩⟩))
    push Not at E
    by_cases Y : Œ (ŝ B) (Ş χ e)
    · have hF : Ş χ e ∈ 𝓧 B t := Ø.2 ⟨Ý _, (Ø.1 F).2, Y⟩
      by_cases δ : Ŧ (𝓖 χ (Ş χ e))
      · have : e ∈ G1 := Ø.2 ⟨F, Ø.2 ⟨hF, δ⟩⟩; simp [this]
      · have : e ∈ Q := Ą _ (Ø.2 ⟨F, Ø.2 ⟨hF, δ⟩, E⟩); simp [this]
    · have hG0 : e ∈ èõ χ t := Ø.2 ⟨F, Y⟩
      by_cases Δ : e ∈ àã χ H t
      · have : e ∈ Q := ą _ (Ø.2 ⟨Δ, E⟩); simp [this]
      · have : e ∈ èõ χ t \ àã χ H t := æ.2 ⟨hG0, Δ⟩; simp [this]
  have hG1c : #G1 ≤ Λ := (Ú fun e r ↦ ë.2 ⟨_, (Ø.1 r).2, 𝓝.2 rfl⟩).trans (é.trans (â fun S y ↦ 𝔐 Υ (Ø.1 y).2))
  have hTc : #Tc ≤ b * n := é.trans ((â fun _ _ ↦ ċ.trans (by rw [ú, è])).trans (by rw [õ, ï]))
  have hQbig : n.choose 2 ≤ j + #Q := by
    have := (𝔖.symm.trans_le (Ú Γ)).trans ((Ā _ Q).trans (Nat.add_le_add_right ((Ā _ Tc).trans
      (Nat.add_le_add_right ((Ā _ _).trans (Nat.add_le_add_right (Ā Z G1) _)) _)) _))
    dsimp [Z, j, Λ, b] at *; omega
  let P : Fin n → ℕ := fun v ↦ #{u ∈ (univ : Ñ n) | s(v, u) ∈ Q}
  have hhs := âò Q M; have R := âò Ο fun e r ↦ (Ø.1 r).2
  have N : ∀ v : Fin n, #{u ∈ (univ : Ñ n) | s(v, u) ∈ Ο} = n - 1 := fun v ↦ by
    rw [show {u ∈ (univ : Ñ n) | s(v, u) ∈ Ο} = univ.erase v by ext u; simp [Ο, eq_comm], ì (Ý _), ú, è]
  rw [ö rfl fun v _ ↦ N v, õ, ú, è, ï, 𝔖] at R
  have d : ∀ v, P v ≤ n - 1 := fun v ↦ (N v) ▸ Ú fun u K ↦ Ø.2 ⟨Ý _, Ø.2 ⟨Ý _, M _ (Ø.1 K).2⟩⟩
  let f : Fin n → ℕ := fun v ↦ n - 1 - P v
  have hsm : ∑ v : Fin n, f v ≤ 2 * j := by
    have h1 : ∑ v : Fin n, f v + ∑ v : Fin n, P v = n * (n - 1) := by
      rw [← ď, ö rfl (fun v _ ↦ show f v + P v = n - 1 by have := d v; dsimp [f]; omega), õ, ú, è, ï]
    dsimp [P] at h1; omega
  let l : Fin n → Ñ n := fun v ↦ {u ∈ (univ : Ñ n) | s(v, u) ∈ X}
  have g : ∀ v w, w ∈ l v → Ş χ s(v, w) ∈ 𝔑 χ t ∧ w ∉ 𝔽 χ t ∧ w ≠ v := fun v w o ↦ by
    simp only [l, Ø, Ý, ä, X] at o; exact ⟨o.2.1, o.2.2 w (by simp), fun h ↦ i _ o.1 (by simp [h])⟩
  let E0 : Fin n → Ñ n := fun v ↦ {u ∈ (univ : Ñ n) | s(v, u) ∈ àã χ H t}
  have L : ∀ v, P v ≤ #(l v) + #(E0 v) := fun v ↦ (Ú fun u K ↦ by
    simp only [Ø, Ý, ä, Q, Ć, Ρ] at K; rcases K with h | h
    · exact Ą _ (by simp [l, h])
    · exact ą _ (by simp [E0, h.1])).trans (Ā _ _)
  let V := {v ∈ (univ : Ñ n) | v ∉ 𝔽 χ t ∧ 7 * n ≤ 8 * P v}
  have T : ∀ v ∈ V, 3 * n ≤ 8 * #(l v) := fun v k ↦ by
    have := (Ø.1 k).2.2; have := L v; have := èç ht Ω θ y v; dsimp [E0] at *; omega
  have ε : ∀ x ΢ a Χ c, Ŕ (ŝ B) H x ΢ → ŏ H x ΢ = Ŝ a Χ c → a ∈ V → Χ ∈ V → c ∈ V → False := fun x ΢ a Χ c hbt Τ ha Ι Y ↦ by
    have Α : ∀ {p q : Fin n}, s(p, q) ∈ ŏ H x ΢ → p ≠ q := fun h hpq ↦ by rw [Ť] at h; exact (ἇ.1 (Ŭ.1 (Κ h.1))).1 hpq
    exact ãð ht hB Θ κ Ω hL Υ hR Κ hbt (Α (Τ ▸ by simp [Ŝ])) (Α (Τ ▸ by simp [Ŝ])) (Α (Τ ▸ by simp [Ŝ])) Τ
      (Ø.1 ha).2.1 (Ø.1 Ι).2.1 (Ø.1 Y).2.1 l g (by have := T a ha; have := T Χ Ι; have := T c Y; omega) σ
  have Μ : ∀ v ∈ V, #(E0 v) ≤ #(univ \ V) := fun v k ↦ çã θ y V ε k
  let x := #(univ \ V)
  have hxb : (n - 8) * x ≤ 16 * j + (n - 8) * b := by
    let U := {v ∈ (univ : Ñ n) | 8 * P v < 7 * n}
    have γ : univ \ V ⊆ 𝔽 χ t ∪ U := fun v k ↦ by
      simp only [æ, Ý, ä, V, Ø, not_and_or, not_not, not_le] at k
      exact k.elim (Ą _) fun h ↦ ą _ (Ø.2 ⟨Ý _, h⟩)
    have hLo : (n - 8) * #U ≤ 16 * j :=
      calc (n - 8) * #U = ∑ _v ∈ U, (n - 8) := by rw [õ, ï, Č]
        _ ≤ ∑ v ∈ U, 8 * f v := â fun v k ↦ by have := (Ø.1 k).2; have := d v; dsimp [f]; omega
        _ ≤ ∑ v : Fin n, 8 * f v := sum_le_sum_of_subset (ò _)
        _ ≤ 16 * j := by rw [← ĝ]; omega
    have := (Ú γ).trans (Ā _ U); have : (n - 8) * x ≤ (n - 8) * (b + #U) := Û _ (by omega); rw [mul_add] at this; omega
  have hVc : #V + x = n := by dsimp [x]; rw [ù (ò _), ú, è]; have := Ú (ò V); simp at this; omega
  have hV3' : 3 ≤ #V := by
    have h1 : (n - 8) * (x + 3) ≤ (n - 8) * n := by grind
    rcases Nat.eq_zero_or_pos (n - 8) with h | h; · omega
    · have := Nat.le_of_mul_le_mul_left h1 h; omega
  have ⟨v, k, hvmin⟩ := exists_min_image V f (î.1 (by omega))
  have ⟨v', hv', hv'min⟩ := exists_min_image (V.erase v) f (î.1 (by rw [ì k]; omega))
  have I : v ≠ v' := fun h ↦ (ÿ.1 hv').1 h.symm
  have C := (ÿ.1 hv').2; have hmv := hvmin v' C
  have ho2 : (n - x - 1) * f v' ≤ 2 * j :=
    (show (n - x - 1) * f v' = ∑ _u ∈ V.erase v, f v' by rw [õ, ï, ì k]; congr 1; omega).trans_le
      ((â fun u K ↦ hv'min u K).trans ((sum_le_sum_of_subset (ò _)).trans hsm))
  have O : ∀ u ∈ V, n - 1 - f u ≤ #(l u) + x := fun u K ↦ by
    have := L u; have := Μ u K; have := d u; dsimp [f]; omega
  let Ν := l v ∩ l v'
  have J : v ∉ Ν := fun h ↦ (g v v (ã.1 h).1).2.2 rfl
  have A : v' ∉ Ν := fun h ↦ (g v' v' (ã.1 h).2).2.2 rfl
  have ⟨S, hSc⟩ := äè ht hB Θ κ Ω hL I Ν J A (𝔑 χ t)
    (fun S y ↦ (Ø.1 (Ø.1 y).1).2.1) (fun w o ↦ ⟨(g v w (ã.1 o).1).1, (g v' w (ã.1 o).2).1⟩)
    (fun S y z β D ↦ by
      rcases β with rfl | rfl | β
      · exact (Ø.1 k).2.1 (Ø.2 ⟨Ý _, S, y, D⟩)
      · exact (Ø.1 C).2.1 (Ø.2 ⟨Ý _, S, y, D⟩)
      · exact (g v z (ã.1 β).1).2.1 (Ø.2 ⟨Ý _, S, y, D⟩))
  let W := {w ∈ Ν | Ş χ s(v, w) = S ∧ Ş χ s(v', w) = S}
  refine ⟨S, v, v', W, x, f v', I, fun h ↦ J (Ø.1 h).1, fun h ↦ A (Ø.1 h).1,
    fun w o ↦ (Ø.1 o).2, fun ⟨w, o⟩ ↦ (Ø.1 o).2.1 ▸ (Ø.1 (g v w (ã.1 (Ø.1 o).1).1).1).1, ?_, ho2, hxb⟩
  have := O v k; have := O v' C; have := d v; have := d v'
  have := Ē (l v) (l v'); have : #(l v ∪ l v') ≤ n := (Ú (ò _)).trans (by simp)
  dsimp [f, j2, Ν, W] at *; omega
end

end

section

variable {n : ℕ}

lemma 𝓆 {C : Type*} [Â C] [Ã C] (p ψ : Fin n → C)
    (h : ∀ c, #(univ.filter (fun v ↦ p v = c)) = #(univ.filter (fun v ↦ ψ v = c))) :
    ∃ τ : Ä (Fin n), ∀ v, ψ (τ v) = p v := by

  have e : ∀ c, {v // p v = c} ≃ {v // ψ v = c} := fun c ↦
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h c])
  let τ : Ä (Ç n) := (Equiv.sigmaFiberEquiv p).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv ψ))
  exact ⟨τ, fun v ↦ (e (p v) ⟨v, rfl⟩).2⟩

def ţ (σ : Ä (Fin n)) (A : Ñ n) : Ñ n := A.map σ.toEmbedding

@[simp] lemma âë {σ : Ä (Fin n)} {A : Ñ n} {v : Fin n} :
    v ∈ ţ σ A ↔ σ.symm v ∈ A := by
  simp [ţ, mem_map_equiv]

lemma Ἇ (σ τ : Ä (Fin n)) (A : Ñ n) :
    ţ (τ * σ) A = ţ τ (ţ σ A) := by aesop
lemma 𝒥 (A : Ñ n) : ţ (1 : Ä (Fin n)) A = A := by aesop
lemma 𝔇 (σ : Ä (Fin n)) (A : Ñ n) : #(ţ σ A) = #A := by
  simp [ţ]

lemma àá (σ : Ä (Fin n)) (A a : Ñ n) :
    ţ σ (A ∩ a) = ţ σ A ∩ ţ σ a := by aesop
def áï (A A' : Ñ n) (v : Fin n) : Fin 4 :=
  if v ∈ A then (if v ∈ A' then 2 else 0) else (if v ∈ A' then 1 else 3)

lemma âê (A a : Ñ n) (c : Fin 4) :
    #((univ : Ñ n).filter (fun v ↦ áï A a v = c)) =
      if c = 0 then #(A \ a) else if c = 1 then #(a \ A) else
      if c = 2 then #(A ∩ a) else #(univ \ (A ∪ a)) := by

  fin_cases c <;> simp [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte,
    Fin.reduceEq] <;> congr 1 <;> ext v <;> rw [Ø] <;> by_cases d : v ∈ A <;>
    by_cases b : v ∈ a <;> simp [áï, d, b]
def 𝔉 (A A' : Ñ n) : À (Ñ n × Ñ n) := by

  exact univ.filter (fun P ↦ #P.1 = #A ∧ #P.2 = #A' ∧
    #(P.1 ∩ P.2) = #(A ∩ A'))

lemma 𝔅 {A a : Ñ n} {P : Ñ n × Ñ n} :
    P ∈ 𝔉 A a ↔ #P.1 = #A ∧ #P.2 = #a ∧ #(P.1 ∩ P.2) = #(A ∩ a) := by

  simp [𝔉]
lemma 𝓟 (σ : Ä (Fin n)) (A a : Ñ n) :
    (ţ σ A, ţ σ a) ∈ 𝔉 A a := by
  rw [𝔅]
  refine ⟨𝔇 _ _, 𝔇 _ _, ?_⟩
  simp; rw [← àá, 𝔇]
lemma àñ {A a : Ñ n} {P : Ñ n × Ñ n}
    (e : P ∈ 𝔉 A a) : ∃ τ : Ä (Fin n), ţ τ A = P.1 ∧ ţ τ a = P.2 := by

  rw [𝔅] at e
  have ⟨i, h, g⟩ := e
  have f : ∀ c, #((univ : Ñ n).filter (fun v ↦ áï A a v = c)) = #((univ : Ñ n).filter (fun v ↦ áï P.1 P.2 v = c)) := by
    intro c
    rw [âê, âê]
    have p : #(A \ a) = #A - #(A ∩ a) := by
      rw [Ň]; congr 1; rw [Ņ]
    have o : #(a \ A) = #a - #(A ∩ a) := by
      rw [Ň]
    have m : #(P.1 \ P.2) = #P.1 - #(P.1 ∩ P.2) := by
      rw [Ň]; congr 1; rw [Ņ]
    have l : #(P.2 \ P.1) = #P.2 - #(P.1 ∩ P.2) := by
      rw [Ň]
    have k : #(univ \ (A ∪ a)) = n - (#A + #a - #(A ∩ a)) := by
      rw [ù (ò _), ú, è]
      have := Ē A a; congr 1; omega
    have j : #(univ \ (P.1 ∪ P.2)) = n - (#P.1 + #P.2 - #(P.1 ∩ P.2)) := by
      rw [ù (ò _), ú, è]
      have := Ē P.1 P.2; congr 1; omega
    split_ifs
    · omega
    · omega
    · omega
    · omega
  have ⟨τ, d⟩ := 𝓆 (áï A a) (áï P.1 P.2) f
  refine ⟨τ, ?_, ?_⟩
  · ext v
    rw [âë]
    have := d (τ.symm v)
    simp [Equiv.apply_symm_apply, áï] at this
    by_contra b
    split_ifs at this <;> simp_all
  · ext v
    rw [âë]
    have := d (τ.symm v)
    simp [Equiv.apply_symm_apply, áï] at this
    by_contra b
    split_ifs at this <;> simp_all
lemma 𝒞 {τ : Ä (Fin n)} {A B : Ñ n} (h : ţ τ A = B) :
    ţ τ⁻¹ B = A := by
  rw [← h, ← Ἇ]; simp [𝒥]

lemma áä (A b : Ñ n) (g : Ñ n × Ñ n → ℕ) :
    (∑ σ : Ä (Fin n), g (ţ σ A, ţ σ b)) * #(𝔉 A b) =
      Fintype.card (Ä (Fin n)) * ∑ P ∈ 𝔉 A b, g P := by

  set k : Ñ n × Ñ n → À (Ä (Ç n)) :=
    fun P ↦ univ.filter (fun σ ↦ (ţ σ A, ţ σ b) = P) with e
  let K := #(k (A, b))
  have a : ∀ P ∈ 𝔉 A b, #(k P) = K := by
    intro P j
    have ⟨τ, o, m⟩ := àñ j
    symm
    apply card_bij (fun σ _ ↦ τ * σ)
    · intro σ i
      simp [e, Prod.mk.injEq] at i ⊢
      rw [Ἇ, Ἇ, i.1, i.2]
      exact Prod.ext o m
    · simp
    · intro l f
      refine ⟨τ⁻¹ * l, ?_, by simp⟩
      simp [e, Prod.mk.injEq] at f ⊢
      rw [Ἇ, Ἇ]
      have q : ţ l A = P.1 := by rw [← f]
      have p : ţ l b = P.2 := by rw [← f]
      rw [q, p]
      exact ⟨𝒞 o, 𝒞 m⟩
  have c : ∀ σ ∈ (Ê : À (Ä (Ç n))), (ţ σ A, ţ σ b) ∈ 𝔉 A b :=
    fun σ _ ↦ 𝓟 σ A b
  have d : ∑ σ : Ä (Ç n), g (ţ σ A, ţ σ b) = K * ∑ P ∈ 𝔉 A b, g P := by
    rw [← sum_fiberwise_of_maps_to c, ĝ]
    apply ö rfl
    intro P j
    rw [← a P j, ĉ, ŋ, Ĳ]
    apply ö rfl
    intro σ i
    rw [(Ø.1 i).2]
  have h : Fintype.card (Ä (Ç n)) = K * #(𝔉 A b) := by
    have := d.symm.trans rfl
    rw [← ú, ĉ, ← (sum_fiberwise_of_maps_to c (fun _ ↦ (1 : ℕ))), Č, ĉ, ŋ, Ĳ]
    apply ö rfl
    intro P j
    rw [← ĉ]
    exact a P j
  rw [d, h]; ring
def 𝓩 (G : Ð n) (S S' : Ñ n) :
    Ð n :=
  univ.filter (fun T ↦ Disjoint T S ∧ Disjoint T S' ∧ S ∪ T ∈ G ∧ S' ∪ T ∈ G)

lemma âí {G : Ð n} {S a T : Ñ n} :
    T ∈ 𝓩 G S a ↔ Disjoint T S ∧ Disjoint T a ∧ S ∪ T ∈ G ∧ a ∪ T ∈ G := by

  simp [𝓩]
def 𝓥 (F : Ð n) : Prop := ∃ c, ∀ T ∈ F, c ∈ T

def 𝓢 (G : Ð n) (Υ : Fin n) (S S' : Ñ n) : Fin n :=
  if h : 𝓥 (𝓩 G S S') then h.choose else Υ

lemma çó {G : Ð n} (Υ : Fin n) {S a : Ñ n}
    (h : 𝓥 (𝓩 G S a)) : ∀ T ∈ 𝓩 G S a, 𝓢 G Υ S a ∈ T := by grind [𝓥, 𝓩, 𝓢]
lemma áà {G : Ð n} (A : ¬ Õ G)
    {S i : Ñ n} (e : Disjoint S i) (z : S.Nonempty) (t : i.Nonempty)
    {T q : Ñ n} (x : T ∈ 𝓩 G S i) (m : q ∈ 𝓩 G S i) (l : T.Nonempty) :
    (T ∩ q).Nonempty := by

  rw [âí] at x m
  have ⟨w, y, C, B⟩ := x
  have ⟨p, o, v, u⟩ := m
  by_contra d
  rw [Ċ, ← ě] at d
  have ⟨a, h⟩ := z
  have ⟨b, r⟩ := t
  have ⟨c, j⟩ := l
  have g := á.1 e h
  have f := á.1 d j
  have k := disjoint_right.1 w h
  apply A
  refine ⟨S ∪ T, C, i ∪ q, u, S ∪ q, v, i ∪ T, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ņ, č, č]
    exact ⟨⟨e, p.symm⟩, ⟨y, d⟩⟩
  · rw [ņ, č, č]
    exact ⟨⟨e, w.symm⟩, ⟨o, d.symm⟩⟩
  · grind
  · exact Ŗ (Ą _ h) (by simp [g, (disjoint_right.1 p h)])
  · exact Ŗ (Ą _ h) (by simp [g, k])
  · exact Ŗ (ą _ j) (by simp [(á.1 w j), f])
  · exact Ŗ (Ą _ h) (by simp [g, k])
  · exact Ŗ (Ą _ r) (by simp [(disjoint_right.1 e r), (disjoint_right.1 o r)])
  · exact (Ŗ (ą _ j) (by simp [(á.1 y j), f])).symm
lemma 𝕩 (k : ℕ) (T : Ñ n) :
    #((univ.powersetCard k).filter (fun S : Ñ n ↦ T ⊆ S)) ≤
      n ^ (k - #T) := by

  calc #((univ.powersetCard k).filter (fun S : Ñ n ↦ T ⊆ S))
      ≤ #(univ.powersetCard (k - #T) : Ð n) := by
        apply å (fun S ↦ S \ T)
        · intro S a
          rw [ę, Ø, Ü] at a
          rw [ę, Ü]
          refine ⟨ò _, ?_⟩
          rw [ù a.2, a.1.2]
        · intro S a d b h
          rw [ę, Ø, Ü] at a b
          have c : S \ T = d \ T := h
          rw [← đ a.2, ← đ b.2, c]
    _ = n.choose (k - #T) := by simp
    _ ≤ n ^ (k - #T) := ė _ _
lemma ãï {q : ℕ} (F : Ð n) (c : ∀ T ∈ F, #T = q)
    (d : ∀ T ∈ F, ∀ t ∈ F, (T ∩ t).Nonempty) (f : ¬ 𝓥 F) :
    #F ≤ q * q * n ^ (q - 2) := by

  rcases F.eq_empty_or_nonempty with u | ⟨m, j⟩
  · grind
  simp [𝓥, not_exists, not_forall] at f
  choose! k i g using f
  have e : F ⊆ m.biUnion (fun a ↦ (k a).biUnion (fun b ↦
      (univ.powersetCard q).filter (fun T : Ñ n ↦ ({a, b} : Ñ n) ⊆ T))) := by
    intro T r
    have ⟨a, p⟩ := d T r m j
    have ⟨b, l⟩ := d T r (k a) (i a)
    rw [ã] at p l
    refine ë.2 ⟨a, p.2, ë.2 ⟨b, l.2, Ø.2 ⟨?_, ?_⟩⟩⟩
    · grind
    · grind
  calc #F ≤ _ := Ú e
    _ ≤ ∑ a ∈ m, #((k a).biUnion (fun b ↦ (univ.powersetCard q).filter
          (fun T : Ñ n ↦ ({a, b} : Ñ n) ⊆ T))) := é
    _ ≤ ∑ _a ∈ m, q * n ^ (q - 2) := by
        apply â
        intro a _
        calc _ ≤ ∑ b ∈ k a, #((univ.powersetCard q).filter
              (fun T : Ñ n ↦ ({a, b} : Ñ n) ⊆ T)) := é
          _ ≤ ∑ _b ∈ k a, n ^ (q - 2) := by
              apply â
              intro b l
              have o : a ≠ b := fun h ↦ g a (h ▸ l)
              have := 𝕩 q ({a, b} : Ñ n)
              rwa [card_pair o] at this
          _ = q * n ^ (q - 2) := by rw [õ, ï, c _ (i a)]
    _ = q * q * n ^ (q - 2) := by rw [õ, ï, c _ j, ħ]
def àä (e : Á (Fin n)) : Ñ n := univ.filter (· ∈ e)

lemma 𝓗 (u v : Fin n) : àä s(u, v) = {u, v} := by

  ext z; simp [àä]

def 𝔍 (G : Ð n) (Υ : Fin n) (B₁ B₂ : Ñ n) : ℕ := #(univ.filter (fun e : Á (Fin n) ↦ 𝕇 G B₁ e ∧ 𝕇 G B₂ e ∧
    𝓢 G Υ (B₁ \ B₂) (B₂ \ B₁) ∉ e ∧ 𝓢 G Υ (B₁ \ B₂) (B₂ \ B₁) ∉ B₁ ∩ B₂))

lemma éæ (G : Ð n) (Υ : Fin n) (B₁ B₂ : Ñ n) :
    𝔍 G Υ B₁ B₂ ≤ #((if 𝓥 (𝓩 G (B₁ \ B₂) (B₂ \ B₁)) then ∅ else
      𝓩 G (B₁ \ B₂) (B₂ \ B₁)).filter (fun R ↦ B₁ ∩ B₂ ⊆ R)) := by
  set f := 𝓢 G Υ (B₁ \ B₂) (B₂ \ B₁)
  apply å (fun e ↦ (B₁ ∩ B₂) ∪ àä e)
  · intro e j
    simp only [į, Ý, ä, Ė] at j
    have ⟨J, I, H, F⟩ := j
    obtain ⟨u, v, rfl, D, l, k, q⟩ := J
    obtain ⟨-, E, C, p⟩ := ἇ.1 I
    show B₁ ∩ B₂ ∪ àä s(u, v) ∈ _
    rw [𝓗]
    have g : (B₁ ∩ B₂) ∪ {u, v} ∈ 𝓩 G (B₁ \ B₂) (B₂ \ B₁) := by
      rw [âí]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [á]; intro z a c
        simp only [Ć, ã, ñ, ê, æ] at a c
        rcases a with h | rfl | rfl <;> simp_all
      · rw [á]; intro z a c
        simp only [Ć, ã, ñ, ê, æ] at a c
        rcases a with h | rfl | rfl <;> simp_all
      · convert q using 1; ext z; simp only [Ć, æ, ã, ñ,
          ê]; tauto
      · convert p using 1; ext z; simp only [Ć, æ, ã, ñ,
          ê]; tauto
    rw [ę, Ø]
    refine ⟨?_, subset_union_left⟩
    split_ifs with o
    · exfalso
      have := çó Υ o _ g
      simp only [Ć, ñ, ê] at this
      rcases this with h | h | h
      · grind
      · grind
      · grind
    · omega
  · intro e j K i h
    simp only [į, Ý, ä, Ė] at j i
    obtain ⟨u, v, rfl, -, l, k, -⟩ := j.1
    obtain ⟨r, A, rfl, -, x, t, -⟩ := i.1
    simp only [𝓗] at h
    have b : ∀ z, z ∈ ({u, v} : Ñ n) ↔ z ∈ ({r, A} : Ñ n) := by
      intro z
      have a := Į (z ∈ ·) h
      simp only [Ć, ã, eq_iff_iff] at a
      constructor
      · intro d
        have : z ∉ B₁ := by simp only [ñ, ê] at d; rcases d with rfl | rfl
                                <;> assumption
        rcases a.1 (Æ d) with h | h
        · grind
        · omega
      · intro d
        have : z ∉ B₁ := by simp only [ñ, ê] at d; rcases d with rfl | rfl
                                <;> assumption
        rcases a.2 (Æ d) with h | h
        · grind
        · omega
    have y := (b u).1 (by simp)
    have w := (b v).1 (by simp)
    have m := (b r).2 (by simp)
    simp only [ñ, ê] at y w m
    rw [ý]
    rcases y with rfl | rfl <;> rcases w with rfl | rfl <;> simp_all
def éî (k' : ℕ) : À (Ñ n × Ñ n) :=
  univ.filter (fun SS ↦ #SS.1 = k' ∧ #SS.2 = k' ∧ Disjoint SS.1 SS.2)

lemma 𝒠 {S c J : Ñ n} (d : Disjoint S c) (a : Disjoint J S)
    (_hJ2 : Disjoint J c) : (S ∪ J) \ (c ∪ J) = S := by
  ext z; simp [not_or]
  constructor
  · grind
  · intro h
    exact ⟨Å h, fun b ↦ á.1 d h b, fun b ↦ á.1 a b h⟩
lemma 𝔄 {S b J : Ñ n} (c : Disjoint S b) :
    (S ∪ J) ∩ (b ∪ J) = J := by
  ext z; simp
  constructor
  · rintro ⟨h | h, a | a⟩
    · exact absurd a (á.1 c h)
    · omega
    · omega
    · omega
  · grind
lemma ἃ {S c J : Ñ n} (h : J ⊆ univ \ (S ∪ c)) :
    Disjoint J S ∧ Disjoint J c := by
  have a : ∀ z ∈ J, z ∉ S ∧ z ∉ c := by grind
  exact ⟨á.2 (fun z b ↦ (a z b).1), á.2 (fun z b ↦ (a z b).2)⟩
lemma 𝓃 {A e : Ñ n} (p : #A = #e)
    (f : Ñ n × Ñ n → ℕ) :
    ∑ P ∈ 𝔉 A e, f P = ∑ k ∈ éî #(A \ e), ∑ J ∈ (univ \ (k.1 ∪ k.2)).powersetCard
      #(A ∩ e), f (k.1 ∪ J, k.2 ∪ J) := by

  have t := card_sdiff_add_card_inter A e
  rw [sum_sigma']
  symm
  refine sum_bij' (fun x _ ↦ (x.1.1 ∪ x.2, x.1.2 ∪ x.2))
    (fun P _ ↦ ⟨(P.1 \ P.2, P.2 \ P.1), P.1 ∩ P.2⟩) (fun x h ↦ ?_) (fun P l ↦ ?_)
    (fun x h ↦ ?_) (fun P l ↦ ?_) (fun x _ ↦ rfl)
  · rw [ĕ] at h
    have ⟨a, j⟩ := h
    rw [éî, Ø] at a
    obtain ⟨-, r, q, i⟩ := a
    rw [Ü] at j
    have ⟨m, d⟩ := j
    have ⟨c, b⟩ := ἃ m
    rw [𝔅]
    refine ⟨?_, ?_, ?_⟩
    · show #(x.1.1 ∪ x.2) = #A
      rw [ø c.symm, r, d]; omega
    · show #(x.1.2 ∪ x.2) = #e
      rw [ø b.symm, q, d]; omega
    · show #((x.1.1 ∪ x.2) ∩ (x.1.2 ∪ x.2)) = _
      rw [𝔄 i, d]
  · rw [𝔅] at l
    have ⟨r, q, u⟩ := l
    have v : #(P.1 \ P.2) = #P.1 - #(P.1 ∩ P.2) := by grind
    rw [ĕ]
    refine ⟨?_, ?_⟩
    · rw [éî, Ø]
      refine ⟨Ý _, ?_, ?_, ?_⟩
      · grind
      · grind
      · show Disjoint (P.1 \ P.2) (P.2 \ P.1)
        rw [á]; intro z o g; rw [æ] at o g; exact o.2 g.1
    · grind
  · rw [ĕ] at h
    have ⟨a, j⟩ := h
    rw [éî, Ø] at a
    obtain ⟨-, -, -, i⟩ := a
    have ⟨c, b⟩ := ἃ (Ü.1 j).1
    simp only [(𝒠 i c b), (𝒠 i.symm b c), (𝔄 (J := x.2) i)]
  · ext1
    · grind
    · grind
lemma 𝔌 {n k : ℕ} (d : 0 < n) (c : 2 * k ≤ n) :
    n ^ k ≤ 2 ^ k * k.factorial * (n - 1).choose k := by
  have a : n ≤ 2 * (n - k) := by omega
  have b : (n - k) ^ k ≤ (n - 1).descFactorial k := by
    simpa [ň (show 1 ≤ n by omega)] using
      (n - 1).pow_sub_le_descFactorial k
  calc
    n ^ k ≤ (2 * (n - k)) ^ k := û a k
    _ = 2 ^ k * (n - k) ^ k := ı _ _ _
    _ ≤ 2 ^ k * (n - 1).descFactorial k := Û _ b
    _ = _ := by rw [Ĥ, ħ]
lemma 𝓄 {n m j : ℕ} (b : n ≤ 2 * m) (c : 2 * j ≤ m) (a : 0 < m) :
    n ^ j ≤ 4 ^ j * j.factorial * m.choose j := by
  calc n ^ j ≤ (2 * m) ^ j := û b j
    _ = 2 ^ j * m ^ j := ı _ _ _
    _ ≤ 2 ^ j * (2 ^ j * j.factorial * m.choose j) := by
        apply Û
        calc m ^ j ≤ 2 ^ j * j.factorial * (m - 1).choose j := (𝔌 a c)
          _ ≤ _ := Û _ (Nat.choose_le_choose j (ġ m 1))
    _ = 4 ^ j * j.factorial * m.choose j := by
        rw [show (4 : ℕ) ^ j = 2 ^ j * 2 ^ j by rw [← ı]; norm_num]; ring
lemma 𝒺 {G : Ð n} {t : ℕ} (b : ∀ E ∈ G, #E = t)
    {S c T : Ñ n} (a : T ∈ 𝓩 G S c) : #T = t - #S := by
  rw [âí] at a
  have := b _ a.2.2.1
  rw [ø a.1.symm] at this
  omega
def èâ (t : ℕ) : ℕ := t * t * 2 ^ t * (4 ^ t * t.factorial)

lemma æì {G : Ð n} {t : ℕ} (a : ∀ E ∈ G, #E = t)
    (i : ¬ Õ G) {S c : Ñ n} (g : Disjoint S c)
    (h : S.Nonempty) (f : c.Nonempty) (Ε : #S < t) :
    #(if 𝓥 (𝓩 G S c) then ∅ else 𝓩 G S c) ≤
      (t - #S) * (t - #S) * n ^ (t - #S - 2) := by
  split_ifs with d
  · simp
  · apply ãï _ (fun T b ↦ 𝒺 a b) _ d
    intro T b j e
    exact áà i g h f b e (by rw [← î, (𝒺 a b)]; omega)
lemma èí {G : Ð n} {t : ℕ} (V : 4 ≤ t)
    (w : ∀ E ∈ G, #E = t) (S : ¬ Õ G) (Υ : Fin n)
    {A d : Ñ n} (T : #A = t - 2) (I : #d = t - 2) (C : A ≠ d)
    (_hint : (A ∩ d).Nonempty) (W : 4 * t ≤ n) :
    ∑ P ∈ 𝔉 A d, 𝔍 G Υ P.1 P.2 ≤ èâ t * #(𝔉 A d) := by
  have x : #A = #d := by rw [T, I]
  have M := card_sdiff_add_card_inter A d
  have b : 0 < #(A \ d) := by
    rw [î]
    by_contra h
    rw [Ċ, sdiff_eq_empty_iff_subset] at h
    exact C (ç h (by omega))
  set f := #(A \ d) with N
  let j := #(A ∩ d)
  rw [𝓃 x, show #(𝔉 A d) = ∑ P ∈ 𝔉 A d, 1 from ĉ _,
    𝓃 x (fun _ ↦ 1), ĝ]
  apply â
  intro a o
  rw [éî, Ø] at o
  obtain ⟨-, y, L, l⟩ := o
  have O : a.1.Nonempty := by rw [← î, y]; exact b
  have D : a.2.Nonempty := by rw [← î, L]; exact b
  set c := (Ê \ (a.1 ∪ a.2)).powersetCard j with H
  set e := if 𝓥 (𝓩 G a.1 a.2) then ∅ else 𝓩 G a.1 a.2 with z
  have k : ∀ J ∈ c, 𝔍 G Υ (a.1 ∪ J) (a.2 ∪ J) ≤ #{R ∈ e | J ⊆ R} := by
    intro J v
    have ⟨u, r⟩ := ἃ (Ü.1 v).1
    have := éæ G Υ (a.1 ∪ J) (a.2 ∪ J)
    rwa [𝒠 l u r, 𝒠 l.symm r u, 𝔄 l] at this
  have i : ∑ J ∈ c, #{R ∈ e | J ⊆ R} =
      ∑ R ∈ e, #{J ∈ c | J ⊆ R} := by
    simp_rw [ā]
    exact Ī
  have g : ∀ R ∈ e, #{J ∈ c | J ⊆ R} ≤ 2 ^ t := by
    intro R p
    have Q : #R = t - f := by
      have F : R ∈ 𝓩 G a.1 a.2 := by
        rw [z] at p; split_ifs at p with h
        · grind
        · omega
      rw [𝒺 w F, y]
    calc #{J ∈ c | J ⊆ R} ≤ #(R.powersetCard j) := by
          apply Ú
          intro J v
          rw [Ø, Ü] at v
          exact Ü.2 ⟨v.2, v.1.2⟩
      _ = (#R).choose j := Ď _ _
      _ ≤ 2 ^ #R := Nat.choose_le_two_pow _ _
      _ ≤ 2 ^ t := Ĕ (by norm_num) (by omega)
  have B : #e ≤ t * t * n ^ j := by
    have := æì w S l O D (by rw [y]; omega)
    rw [y] at this
    have U : t - f - 2 = j := by omega
    rw [U] at this
    calc #e ≤ (t - f) * (t - f) * n ^ j := this
      _ ≤ t * t * n ^ j := by gcongr <;> omega
  have q : #c = (n - 2 * f).choose j := by
    rw [H, Ď, ù (ò _), ú, è,
      ø l, y, L]
    congr 1; omega
  have K : n ^ j ≤ 4 ^ t * t.factorial * #c := by
    rw [q]
    have := 𝓄 (n := n) (m := n - 2 * f) (j := j) (by omega) (by omega)
      (by omega)
    calc n ^ j ≤ 4 ^ j * j.factorial * (n - 2 * f).choose j := this
      _ ≤ 4 ^ t * t.factorial * (n - 2 * f).choose j := by
          apply Ù
          apply Ĝ
          · exact Ĕ (by norm_num) (by omega)
          · exact Nat.factorial_le (by omega)
  calc ∑ J ∈ c, 𝔍 G Υ (a.1 ∪ J) (a.2 ∪ J) ≤ ∑ J ∈ c, #{R ∈ e | J ⊆ R} :=
        â k
    _ = ∑ R ∈ e, #{J ∈ c | J ⊆ R} := i
    _ ≤ ∑ _R ∈ e, 2 ^ t := â g
    _ = #e * 2 ^ t := by rw [õ, ï]
    _ ≤ t * t * n ^ j * 2 ^ t := Ù _ B
    _ ≤ t * t * (4 ^ t * t.factorial * #c) * 2 ^ t := by gcongr
    _ = èâ t * ∑ _J ∈ c, 1 := by rw [èâ, ← ĉ]; ring
lemma 𝓉 {U : Ñ n} {f : Fin n} (i : f ∈ U) {j : ℕ} (p : 1 ≤ j) :
    #((U.powersetCard j).filter (f ∈ ·)) * #U = j * #(U.powersetCard j) := by

  have l : #((U.powersetCard j).filter (f ∈ ·)) = #((U.erase f).powersetCard (j - 1)) := by
    symm
    apply card_bij (fun J _ ↦ insert f J)
    · grind
    · intro J a o e h
      have d : f ∉ J := fun g ↦ by have := (Ü.1 a).1 g; simp at this
      have b : f ∉ o := fun g ↦ by have := (Ü.1 e).1 g; simp at this
      rw [← erase_insert d, ← erase_insert b, h]
    · intro J a
      rw [Ø, Ü] at a
      refine ⟨J.erase f, ?_, þ a.2⟩
      rw [Ü]
      exact ⟨erase_subset_erase _ a.1.1, by rw [ì a.2, a.1.2]⟩
  rw [l, Ď, Ď, ì i]
  obtain ⟨m, k⟩ : ∃ m, #U = m + 1 := ⟨#U - 1, by
    have := î.2 ⟨f, i⟩; omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, j = c + 1 := ⟨j - 1, by omega⟩
  rw [k]
  simp
  have := Nat.add_one_mul_choose_eq m c; linarith
lemma èä {G : Ð n} (Υ : Fin n) {A b : Ñ n}
    (h : #A = #b) (c : (A ∩ b).Nonempty) :
    (∑ P ∈ 𝔉 A b, if 𝓢 G Υ (P.1 \ P.2) (P.2 \ P.1) ∈ P.1 ∩ P.2 then 1 else 0) *
      (n - 2 * #(A \ b)) ≤ #(A ∩ b) * #(𝔉 A b) := by
  rw [𝓃 h, show #(𝔉 A b) = ∑ P ∈ 𝔉 A b, 1 from ĉ _,
    𝓃 h (fun _ ↦ 1), ĝ, ŋ]
  apply â
  intro a d
  rw [éî, Ø] at d
  obtain ⟨-, q, p, i⟩ := d
  set U := Ê \ (a.1 ∪ a.2)
  have o : #U = n - 2 * #(A \ b) := by
    rw [ù (ò _), ú, è,
      ø i, q, p]; ring_nf
  set f := 𝓢 G Υ a.1 a.2
  have j : ∀ J ∈ U.powersetCard #(A ∩ b),
      (if 𝓢 G Υ ((a.1 ∪ J, a.2 ∪ J).1 \ (a.1 ∪ J, a.2 ∪ J).2)
        ((a.1 ∪ J, a.2 ∪ J).2 \ (a.1 ∪ J, a.2 ∪ J).1) ∈
        (a.1 ∪ J, a.2 ∪ J).1 ∩ (a.1 ∪ J, a.2 ∪ J).2 then 1 else 0) =
      if f ∈ J then 1 else 0 := by
    intro J l
    have ⟨g, e⟩ := ἃ (Ü.1 l).1
    simp [𝒠 i g e, 𝒠 i.symm e g, 𝔄 i, f]
  rw [ö rfl j, ← ā, ← o, ← ĉ]
  by_cases m : f ∈ U
  · rw [𝓉 m (î.2 c)]
  · have : (U.powersetCard #(A ∩ b)).filter (f ∈ ·) = ∅ := by
      rw [filter_eq_empty_iff]
      intro J l k
      exact m ((Ü.1 l).1 k)
    rw [this]; simp
def äç (G : Ð n) (B : Ñ n) : ℕ := #(univ.filter (fun e ↦ 𝕇 G B e))

lemma çí {G : Ð n} {t : ℕ} (_ht : 2 ≤ t) (f : ∀ E ∈ G, #E = t) :
    #G * t.choose 2 ≤ ∑ B ∈ (univ : Ñ n).powersetCard (t - 2), äç G B := by
  have d : #(G.sigma (fun E ↦ E.offDiag.image (fun p ↦ s(p.1, p.2)))) = #G * t.choose 2 := by
    rw [İ, ö rfl (fun E g ↦ by
      rw [show (E.offDiag.image (fun p ↦ s(p.1, p.2))) = E.offDiag.image Sym2.mk.uncurry from rfl,
        Sym2.card_image_offDiag, f E g]), õ, ï]
  rw [← d]
  simp only [äç]
  rw [← İ]
  apply å (fun x ↦ ⟨x.1 \ àä x.2, x.2⟩)
  · intro x c
    simp only [coe_sigma, Set.mem_sigma_iff, ę, à, Ă] at c
    obtain ⟨g, ⟨u, v⟩, ⟨hu, hv, huv⟩, he⟩ := c
    simp only [coe_sigma, Set.mem_sigma_iff, ę, Ü, ò, ä,
      Ø, Ý]
    rw [← he, 𝓗]
    have a : ({u, v} : Ñ n) ⊆ x.1 := by grind
    refine ⟨?_, ?_⟩
    · grind
    · rw [ἇ]
      refine ⟨huv, by simp, by simp, ?_⟩
      convert g using 1
      ext z; simp only [ñ, æ, ê]
      constructor
      · grind
      · intro h; by_cases k : z = u
        · omega
        · by_cases j : z = v
          · omega
          · grind
  · intro x c y i h
    simp only [Sigma.mk.injEq] at h
    have ⟨k, j⟩ := h
    have e := eq_of_heq j
    simp only [coe_sigma, Set.mem_sigma_iff, ę, à, Ă] at c i
    obtain ⟨-, ⟨u, v⟩, ⟨hu, hv, -⟩, he⟩ := c
    obtain ⟨-, ⟨m, l⟩, ⟨hu', hv', -⟩, he'⟩ := i
    have a : àä x.2 ⊆ x.1 := by grind [àä, 𝓗]
    have b : àä y.2 ⊆ y.1 := by grind [àä, 𝓗]
    have : x.1 = y.1 := by
      rw [← đ a, ← đ b, k, e]
    exact Sigma.ext this (heq_of_eq e)
section

variable {k q : ℕ}

def éì (Β : k * q ≤ n) (i : Fin k) (a : Fin q) : Fin n :=
  ⟨i.val * q + a.val, by
    have h1 : i.val * q + a.val < (i.val + 1) * q := by rw [add_mul, Ĳ]; omega
    have h2 : (i.val + 1) * q ≤ k * q := Ù _ (by omega)
    omega⟩

lemma äó (Β : k * q ≤ n) {i b : Fin k} {a c : Fin q} (h : éì Β i a = éì Β b c) : i = b ∧ a = c := by
  simp [éì, Fin.mk.injEq] at h
  have e := a.isLt
  have Ε := lt_of_le_of_lt (Nat.zero_le _) e
  have g : (i.1 * q + a.1) / q = i.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ Ε, Nat.div_eq_of_lt e, zero_add]
  have f : (b.1 * q + c.1) / q = b.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ Ε, Nat.div_eq_of_lt c.isLt, zero_add]
  have d : i.1 = b.1 := by rw [← g, ← f, h]
  refine ⟨Fin.ext d, Fin.ext ?_⟩
  rw [d] at h; omega
def áò (Β : k * q ≤ n) (x : Fin k → Fin q) : Ñ n := univ.image (fun i ↦ éì Β i (x i))

lemma àë (Β : k * q ≤ n) {x : Fin k → Fin q} {v : Fin n} : v ∈ áò Β x ↔ ∃ i, éì Β i (x i) = v := by
  simp [áò]

lemma çì (Β : k * q ≤ n) (x : Fin k → Fin q) : #(áò Β x) = k := by
  rw [áò, Ĉ, ú, è]
  intro i a h
  exact (äó Β h).1
lemma çë (Β : k * q ≤ n) {x y : Fin k → Fin q} (h : (áò Β x ∩ áò Β y).Nonempty) : ∃ i, x i = y i := by
  have ⟨v, a⟩ := h
  rw [ã, àë, àë] at a
  obtain ⟨⟨i, b⟩, ⟨i', hi'⟩⟩ := a
  have ⟨d, c⟩ := äó Β (b.trans hi'.symm)
  subst d
  exact ⟨i, c⟩
lemma çä (Β : k * q ≤ n) {x y : Fin k → Fin q} (h : áò Β x = áò Β y) : x = y := by
  funext i
  have : éì Β i (x i) ∈ áò Β y := h ▸ (àë Β).2 ⟨i, rfl⟩
  have ⟨d, a⟩ := (àë Β).1 this
  have ⟨c, b⟩ := äó Β a
  subst c
  exact b.symm
def 𝔗 (c : Fin k → Fin q) (s : Fin q) : Fin k → Fin q := fun i ↦ c i + s

lemma áó (Β : k * q ≤ n) {c : Fin k → Fin q} {s b : Fin q} (a : s ≠ b) :
    Disjoint (áò Β (𝔗 c s)) (áò Β (𝔗 c b)) := by
  rw [ě, ← Ċ]
  intro h
  have ⟨i, d⟩ := çë Β h
  simp only [𝔗] at d
  exact a (add_left_cancel d)
def áæ (Β : k * q ≤ n) (c : Fin k → Fin q) : Ð n :=
  univ.image (fun s ↦ áò Β (𝔗 c s))

lemma çò (Β : k * q ≤ n) (c : Fin k → Fin q) (Η : 0 < k) : #(áæ Β c) = q := by
  rw [áæ, Ĉ, ú, è]
  intro s a h
  have := congrFun (çä Β h) ⟨0, Η⟩
  simpa [𝔗] using this
def Ŷ (Η : 0 < k) (Ε : 0 < q) : À (Fin k → Fin q) :=
  univ.filter (fun c ↦ c ⟨0, Η⟩ = ⟨0, Ε⟩)

lemma åï (Β : k * q ≤ n) (Η : 0 < k) (Ε : 0 < q) {c e : Fin k → Fin q}
    (f : c ∈ Ŷ Η Ε) (a : e ∈ Ŷ Η Ε) {A : Ñ n} (j : A ∈ áæ Β c)
    (g : A ∈ áæ Β e) : c = e := by
  simp only [áæ, à, Ý, ä] at j g
  obtain ⟨s, rfl⟩ := j
  have ⟨l, d⟩ := g
  have h := çä Β d
  have Υ := congrFun h ⟨0, Η⟩
  simp only [Ŷ, Ø, Ý, ä] at f a
  simp only [𝔗, f, a] at Υ
  have b := add_left_cancel Υ
  subst b
  funext i
  have := congrFun h i
  simp only [𝔗] at this
  exact (add_right_cancel this).symm
lemma åó (Β : k * q ≤ n) {c : Fin k → Fin q} {A b : Ñ n}
    (d : A ∈ áæ Β c) (a : b ∈ áæ Β c) : A = b ∨ Disjoint A b := by
  simp [áæ] at d a
  obtain ⟨s, rfl⟩ := d
  obtain ⟨e, rfl⟩ := a
  by_cases h : s = e
  · grind
  · right; exact áó Β h
lemma ãì (Η : 0 < k) (Ε : 0 < q) : q ^ (k - 1) ≤ #(Ŷ Η Ε) := by

  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  calc q ^ (a + 1 - 1) = #(Ê : À (Ç a → Ç q)) := by simp
    _ ≤ #(Ŷ Η Ε) := by
        apply å
          (fun y : Ç a → Ç q ↦ (Fin.cons ⟨0, Ε⟩ y : Ç (a + 1) → Ç q))
        · intro y _
          simp only [Ŷ, į, Ý, ä, Ė]
          rfl
        · intro y _ b _ h
          exact Fin.cons_right_injective _ h
def 𝒟 (Β : k * q ≤ n) (Η : 0 < k) (Ε : 0 < q)
    (β : Fin (#(Ŷ Η Ε) / k)) : Ð n :=
  (univ : Ñ k).biUnion (fun l ↦ áæ Β ((Ŷ Η Ε).equivFin.symm
    ⟨β.val * k + l.val, by
      have h1 : β.val * k + l.val < (β.val + 1) * k := by rw [add_mul, Ĳ]; omega
      have h2 : (β.val + 1) * k ≤ #(Ŷ Η Ε) / k * k := Ù _ (by omega)
      have h3 := ĩ #(Ŷ Η Ε) k
      omega⟩).1)

lemma èì {k N : ℕ} {β a : Fin (N / k)} {l b : Fin k} (h : β.1 * k + l.1 = a.1 * k + b.1) :
    β = a ∧ l = b := by
  have Η := lt_of_le_of_lt (Nat.zero_le _) l.isLt
  have e : (β.1 * k + l.1) / k = β.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ Η, Nat.div_eq_of_lt l.isLt, zero_add]
  have d : (a.1 * k + b.1) / k = a.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ Η, Nat.div_eq_of_lt b.isLt, zero_add]
  have c : β.1 = a.1 := by rw [← e, ← d, h]
  refine ⟨Fin.ext c, Fin.ext ?_⟩
  rw [c] at h; omega
lemma àì {Β : k * q ≤ n} {Η : 0 < k} {Ε : 0 < q} {β : Fin (#(Ŷ Η Ε) / k)}
    {A : Ñ n} : A ∈ 𝒟 Β Η Ε β ↔ ∃ l : Fin k, A ∈ áæ Β ((Ŷ Η Ε).equivFin.symm
      ⟨β.1 * k + l.1, by
        have h1 : β.1 * k + l.1 < (β.1 + 1) * k := by rw [add_mul, Ĳ]; omega
        have b : (β.1 + 1) * k ≤ #(Ŷ Η Ε) / k * k := Ù _ (by omega)
        have a := ĩ #(Ŷ Η Ε) k
        omega⟩).1 := by
  simp [𝒟]
lemma 𝕚 {Β : k * q ≤ n} {Η : 0 < k} {Ε : 0 < q} {β : Fin (#(Ŷ Η Ε) / k)}
    {A : Ñ n} (b : A ∈ 𝒟 Β Η Ε β) : #A = k := by
  have ⟨l, a⟩ := àì.1 b
  simp [áæ] at a
  obtain ⟨s, rfl⟩ := a
  exact çì Β _
lemma áð {Β : k * q ≤ n} {Η : 0 < k} {Ε : 0 < q} {β a : Fin (#(Ŷ Η Ε) / k)}
    {l b : Fin k} {A : Ñ n}
    (d : A ∈ áæ Β ((Ŷ Η Ε).equivFin.symm ⟨β.1 * k + l.1, by
        have d : β.1 * k + l.1 < (β.1 + 1) * k := by rw [add_mul, Ĳ]; omega
        have c : (β.1 + 1) * k ≤ #(Ŷ Η Ε) / k * k := Ù _ (by omega)
        have f := ĩ #(Ŷ Η Ε) k
        omega⟩).1)
    (c : A ∈ áæ Β ((Ŷ Η Ε).equivFin.symm ⟨a.1 * k + b.1, by
        have d : a.1 * k + b.1 < (a.1 + 1) * k := by rw [add_mul, Ĳ]; omega
        have c : (a.1 + 1) * k ≤ #(Ŷ Η Ε) / k * k := Ù _ (by omega)
        have f := ĩ #(Ŷ Η Ε) k
        omega⟩).1) : β = a ∧ l = b := by
  have := åï Β Η Ε (Subtype.mem _) (Subtype.mem _) d c
  have e := (Ŷ Η Ε).equivFin.symm.injective (Subtype.ext this)
  simp [Fin.mk.injEq] at e
  exact èì e
lemma äá {Β : k * q ≤ n} {Η : 0 < k} {Ε : 0 < q} {β d : Fin (#(Ŷ Η Ε) / k)}
    (a : β ≠ d) : Disjoint (𝒟 Β Η Ε β) (𝒟 Β Η Ε d) := by
  rw [á]
  intro A f c
  have ⟨l, e⟩ := àì.1 f
  have ⟨g, b⟩ := àì.1 c
  exact a (áð e b).1
lemma 𝔈 {Β : k * q ≤ n} {Η : 0 < k} {Ε : 0 < q} (β : Fin (#(Ŷ Η Ε) / k)) :
    #(𝒟 Β Η Ε β) = k * q := by
  rw [𝒟, ļ]
  · rw [ö rfl (fun l _ ↦ çò Β _ Η), õ, ú, è,
      ï]
  · intro l _ d _ a
    rw [Function.onFun, á]
    intro A c b
    exact a (áð c b).2
lemma æç {Β : k * q ≤ n} {Η : 0 < k} {Ε : 0 < q} (β : Fin (#(Ŷ Η Ε) / k)) :
    ∃ Θ : ↥(𝒟 Β Η Ε β) → Fin k,
      ∀ A a : ↥(𝒟 Β Η Ε β), Θ A = Θ a → A = a ∨ Disjoint A.1 a.1 := by
  choose Θ κ using fun A : ↥(𝒟 Β Η Ε β) ↦ àì.1 A.2
  refine ⟨Θ, fun A a h ↦ ?_⟩
  have b := κ A
  rw [h] at b
  rcases åó Β b (κ a) with c | c
  · grind
  · grind
end

lemma ἐ (σ : Ä (Fin n)) : Function.Injective (ţ σ) := by
  intro A B h
  rw [← 𝒞 (rfl : ţ σ A = ţ σ A), h, 𝒞 rfl]

lemma ãó (σ : Ä (Fin n)) {A a : Ñ n} (h : Disjoint A a) :
    Disjoint (ţ σ A) (ţ σ a) := by simp_all [ţ]
def Ÿ (σ : Ä (Fin n)) (B : Ð n) :
    Ð n := B.image (ţ σ)

lemma âñ (σ : Ä (Fin n)) (B : Ð n) :
    #(Ÿ σ B) = #B := Ĉ _ (ἐ σ)

lemma âð (σ : Ä (Fin n)) {B c : Ð n} (h : Disjoint B c) :
    Disjoint (Ÿ σ B) (Ÿ σ c) := by
  rw [á]
  intro A e a
  obtain ⟨i, f, rfl⟩ := à.1 e
  have ⟨g, b, d⟩ := à.1 a
  rw [ἐ σ d] at b
  exact á.1 h f b
lemma 𝕋 (σ : Ä (Fin n)) {B : Ð n} {k : ℕ}
    (a : ∀ A ∈ B, #A = k) : ∀ A ∈ Ÿ σ B, #A = k := by
  intro A b
  obtain ⟨d, c, rfl⟩ := à.1 b
  rw [𝔇]; exact a d c
lemma äê (σ : Ä (Fin n)) {B : Ð n} {k : ℕ}
    (h : ∃ Θ : ↥B → Fin k, ∀ A a : ↥B, Θ A = Θ a → A = a ∨ Disjoint A.1 a.1) :
    ∃ Θ : ↥(Ÿ σ B) → Fin k,
      ∀ A a : ↥(Ÿ σ B), Θ A = Θ a → A = a ∨ Disjoint A.1 a.1 := by
  have ⟨Θ, κ⟩ := h
  have c : ∀ A : ↥(Ÿ σ B), ţ σ⁻¹ A.1 ∈ B := by
    intro A
    have ⟨i, g, e⟩ := à.1 A.2
    rw [← e, ← Ἇ]; simpa [𝒥] using g
  refine ⟨fun A ↦ Θ ⟨ţ σ⁻¹ A.1, c A⟩, fun A a f ↦ ?_⟩
  have b : ∀ A : ↥(Ÿ σ B), ţ σ (ţ σ⁻¹ A.1) = A.1 := by
    intro A; rw [← Ἇ]; simp [𝒥]
  rcases κ _ _ f with d | d
  · grind
  · right
    rw [← b A, ← b a]
    exact ãó σ d
def 𝔼 (X : Ð n) : À (Ñ n × Ñ n) :=
  (X ×ˢ X).filter (fun p ↦ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).Nonempty)

lemma æð (σ : Ä (Fin n)) (B : Ð n) (g : Ñ n × Ñ n → ℕ) :
    ∑ p ∈ 𝔼 (Ÿ σ B), g p = ∑ p ∈ 𝔼 B, g (ţ σ p.1, ţ σ p.2) := by

  symm
  apply sum_nbij' (fun p ↦ (ţ σ p.1, ţ σ p.2)) (fun p ↦ (ţ σ⁻¹ p.1, ţ σ⁻¹ p.2))
  · intro p a
    simp only [𝔼, Ø, í, Ÿ] at a ⊢
    refine ⟨⟨Ō _ a.1.1, Ō _ a.1.2⟩,
      fun h ↦ a.2.1 (ἐ σ h), ?_⟩
    rw [← àá]; have ⟨v, b⟩ := a.2.2; exact ⟨σ v, by simp [b]⟩
  · intro p a
    simp only [𝔼, Ø, í, Ÿ] at a ⊢
    have f : ţ σ⁻¹ p.1 ∈ B := by
      have ⟨A, d, c⟩ := à.1 a.1.1
      rw [← c, ← Ἇ]; simpa [𝒥] using d
    have e : ţ σ⁻¹ p.2 ∈ B := by
      have ⟨A, d, c⟩ := à.1 a.1.2
      rw [← c, ← Ἇ]; simpa [𝒥] using d
    refine ⟨⟨f, e⟩, fun h ↦ a.2.1 (ἐ σ⁻¹ h), ?_⟩
    rw [← àá]; have ⟨v, b⟩ := a.2.2
    exact ⟨σ⁻¹ v, by simpa [Equiv.Perm.inv_def] using b⟩
  · intro p _; simp [← Ἇ, 𝒥]
  · intro p _; simp [← Ἇ, 𝒥]
  · simp
def ãã (G : Ð n) (Υ : Fin n) (X : Ð n) :
    Ó ↥X n :=
  univ.filter (fun p ↦ ∃ A' ∈ X, A' ≠ p.1.1 ∧ (p.1.1 ∩ A').Nonempty ∧ 𝕇 G p.1.1 p.2 ∧
    𝕇 G A' p.2 ∧ 𝓢 G Υ (p.1.1 \ A') (A' \ p.1.1) ∉ p.2 ∧
    𝓢 G Υ (p.1.1 \ A') (A' \ p.1.1) ∉ p.1.1 ∩ A')

def äì (G : Ð n) (Υ : Fin n) (X : Ð n) :
    Ó ↥X n :=
  ť G X \ ãã G Υ X

lemma çé (G : Ð n) (Υ : Fin n) (X : Ð n) :
    äì G Υ X ⊆ ť G X := ð

lemma æê (G : Ð n) (Υ : Fin n) (X : Ð n) :
    #(ť G X) ≤ #(äì G Υ X) + ∑ p ∈ 𝔼 X, 𝔍 G Υ p.1 p.2 := by

  have h : #(ť G X) ≤ #(äì G Υ X) + #(ãã G Υ X) := by grind [ť, äì, ãã]
  have a : ∀ p ∈ 𝔼 X, p.1 ∈ X := fun p d ↦ (í.1 (Ø.1 d).1).1
  have g : #(ãã G Υ X) ≤ ∑ p ∈ 𝔼 X, 𝔍 G Υ p.1 p.2 := by
    rw [← sum_attach]
    calc #(ãã G Υ X) ≤ #((𝔼 X).attach.biUnion (fun p ↦
          (univ.filter (fun e : Á (Ç n) ↦ 𝕇 G p.1.1 e ∧ 𝕇 G p.1.2 e ∧
            𝓢 G Υ (p.1.1 \ p.1.2) (p.1.2 \ p.1.1) ∉ e ∧
            𝓢 G Υ (p.1.1 \ p.1.2) (p.1.2 \ p.1.1) ∉ p.1.1 ∩ p.1.2)).image
          (fun e ↦ ((⟨p.1.1, a p.1 p.2⟩ : ↥X), e)))) := by
          apply Ú
          rintro ⟨A, e⟩ hAe
          simp only [ãã, Ø, Ý, ä] at hAe
          have ⟨i, c, f, b, h, g, k, j⟩ := hAe
          have d : (A.1, i) ∈ 𝔼 X := by
            simp only [𝔼, Ø, í]
            exact ⟨⟨A.2, c⟩, Ne.symm f, b⟩
          refine ë.2 ⟨⟨(A.1, i), d⟩, mem_attach _ _, à.2 ⟨e, ?_, rfl⟩⟩
          simp only [Ø, Ý, ä]
          exact ⟨h, g, k, j⟩
      _ ≤ ∑ p ∈ (𝔼 X).attach, #(univ.filter (fun e : Á (Ç n) ↦ 𝕇 G p.1.1 e ∧
            𝕇 G p.1.2 e ∧ 𝓢 G Υ (p.1.1 \ p.1.2) (p.1.2 \ p.1.1) ∉ e ∧
            𝓢 G Υ (p.1.1 \ p.1.2) (p.1.2 \ p.1.1) ∉ p.1.1 ∩ p.1.2)) :=
          é.trans (â (fun p _ ↦ ċ))
      _ = _ := by rfl
  omega
lemma èæ (G : Ð n) (Υ : Fin n) (X : Ð n) :
    #(ő (ŝ X) (äì G Υ X)) ≤ #((𝔼 X).filter (fun p ↦ 𝓢 G Υ (p.1 \ p.2) (p.2 \ p.1) ∈ p.1 ∩ p.2)) := by

  apply å (fun p ↦ (p.1.1, p.2.1))
  · rintro ⟨A, c⟩ hp
    simp only [ő, į, Ă, Ý, ä, Ė] at hp
    have ⟨a, i, d⟩ := hp
    simp only [į, 𝔼, Ø, í, Ė]
    refine ⟨⟨⟨A.2, c.2⟩, fun h ↦ a (Subtype.ext h), i⟩, ?_⟩
    by_contra j
    apply d
    refine ⟨𝓢 G Υ (A.1 \ c.1) (c.1 \ A.1), fun e g ↦ ?_⟩
    rw [Ť] at g
    have ⟨l, k⟩ := g
    by_contra f
    have b := (æ.1 l)
    apply b.2
    simp only [ãã, Ø, Ý, ä]
    exact ⟨c.1, c.2, fun h ↦ a (Subtype.ext h.symm), i, Ŭ.1 b.1, (Ŭ.1 (æ.1 k).1), f, j⟩
  · simp
end

section

variable {n : ℕ}

def áâ (t : ℕ) : ℕ := 2 ^ ((t - 2) * (t - 2) + 1)


lemma ãò {a b : ℕ} (h : a * a ≤ b) : a < Nat.sqrt b + 1 := by
  have := Nat.le_sqrt.2 h
  omega

def éï (n t : ℕ) : ℕ := Nat.sqrt (n * áâ t * (2 * (n * n) + n * áâ t * n)) + 1

lemma ãâ {t : ℕ} (h : 4 ≤ t) {G : Ð n}
    (ε : ¬ Õ G) (L : ἔ t G) (Υ : Fin n)
    {X : Ð n} (f : ∀ A ∈ X, #A = t - 2)
    (o : ∃ Θ : ↥X → Fin (t - 2), ∀ A A' : ↥X, Θ A = Θ A' → A = A' ∨ Disjoint A.1 A'.1)
    (Y : #X ≤ n) (ς : ↥X) {b : ℕ} (σ : #(ő (ŝ X) (äì G Υ X)) ≤ b)
    (g : ℕ)
    (Ν : t * n.choose 2 + ∑ p ∈ 𝔼 X, 𝔍 G Υ p.1 p.2 +
      (9 * (n * #(ő (ŝ X) (äì G Υ X))) +
        10 * (n * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2))) +
        n * ((t - 2) * (t - 2) * #(ő (ŝ X) (äì G Υ X)))) ≤ #(ť G X) + g)
    (y : 24 * ((b * áâ t) * (b * áâ t) + 2) ≤ n)
    (Ι : 16 * (4 * g + éï n t + (b * áâ t * (t - 2)) * n) + (n - 8) * (b * áâ t * (t - 2)) +
      3 * (n - 8) ≤ (n - 8) * n) :
    ∃ S : À ↥X, ∃ W : Ñ n, ∃ x m : ℕ,
      (W.Nonempty → #S = t - 2) ∧
      (∀ w ∈ W, ∀ J ∈ W, w ≠ J → ∀ c, æï t G w J c → ∀ T ∈ S, c ∈ T.1) ∧
      n ≤ #W + (b * áâ t) * (b * áâ t) + 2 + 2 * m + 2 * x ∧
      (n - x - 1) * m ≤ 2 * (4 * g + éï n t + (b * áâ t * (t - 2)) * n) ∧
      (n - 8) * x ≤ 16 * (4 * g + éï n t + (b * áâ t * (t - 2)) * n) +
        (n - 8) * (b * áâ t * (t - 2)) := by
  have ⟨Θ, κ⟩ := o
  set D := (t - 2) * (t - 2) with ΢
  set F := äì G Υ X with Ρ
  have a : F ⊆ ť G X := çé G Υ X
  have j := 𝓚 h f ε Υ (G := G)
  have ξ : ů (ŝ X) F := j.mono a
  have θ := (áî h f L).mono a j
  have U : ∀ u v, u ≠ v → 𝕘 F u v → ∃ w, æí (ŝ X) F s(u, v) w := by
    intro u v O _
    have ⟨w, N⟩ := åñ h f L O (B := X)
    exact ⟨w, ãè a N⟩
  have R : ∀ p ∈ F, ¬ p.2.IsDiag := fun p P ↦ åð p (a P)
  have Z : ∀ A, #(ἆ (ŝ X) A) ≤ D := fun A ↦ 𝕌 Θ κ A (f A.1 A.2)
  have ⟨χ, e, V, Κ, Λ⟩ :=
    𝓏 (äë X) Z F R ξ θ U Υ ς
  have Ω : ∀ p ∈ χ, 𝕇 G p.1.1 p.2 := fun p P ↦ Ŭ.1 (a (e P))
  
  have i : Fintype.card ↥X ≤ n := by rw [ō]; exact Y
  have Γ : (Fintype.card ↥X).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 i
  have Α : #(ť G X) ≤ #F + ∑ p ∈ 𝔼 X, 𝔍 G Υ p.1 p.2 := æê G Υ X
  have l : (t - 2) * n.choose 2 ≤ #χ + g := by
    have β : 9 * (Fintype.card ↥X * #(ő (ŝ X) F)) ≤ 9 * (n * #(ő (ŝ X) F)) :=
      Û _ (Ù _ i)
    have α : 10 * (Fintype.card ↥X * D * D) ≤ 10 * (n * D * D) :=
      Û _ (Ù _ (Ù _ i))
    have υ : t * n.choose 2 = (t - 2) * n.choose 2 + 2 * n.choose 2 := by
      rw [← add_mul]; congr 1; omega
    omega
  
  have d : #(𝔑 χ t) ≤ b * áâ t :=
    (æé h f Θ κ e).trans (Ù _ σ)
  have δ := (åê h f).trans (Ù _ d)
  have H : #(ää χ t) ≤ n * áâ t := by
    calc #(ää χ t) ≤ #(𝓧 X t) := Ú (Ě _ _)
      _ ≤ #(Ê : À ↥X) * áâ t := ãõ Θ κ h f
      _ ≤ n * áâ t := by
          apply Ù; rw [ú]; exact i
  have Ο : ∑ S ∈ ää χ t, #(Ř χ Υ S) ≤ éï n t := by
    have : (∑ S ∈ ää χ t, #(Ř χ Υ S)) * (∑ S ∈ ää χ t, #(Ř χ Υ S)) ≤
        n * áâ t * (2 * (n * n) + n * áâ t * n) := by
      rw [← sq]
      refine (æô h f Θ κ Ω L Υ).trans ?_
      exact Ĝ H (ĳ (Ù _ H) _)
    exact (ãò this).le
  have k : 24 * (#(𝔑 χ t) * #(𝔑 χ t) + 2) ≤ n :=
    ī (Û _ (Ł (Ĝ d d) _)) y
  have E : 4 * g + (∑ S ∈ ää χ t, #(Ř χ Υ S)) + #(𝔽 χ t) * n ≤
      4 * g + éï n t + (b * áâ t * (t - 2)) * n := by gcongr
  have C : 16 * (4 * g + (∑ S ∈ ää χ t, #(Ř χ Υ S)) + #(𝔽 χ t) * n) +
      (n - 8) * #(𝔽 χ t) + 3 * (n - 8) ≤ (n - 8) * n := by
    have := Û (n - 8) δ
    omega
  have ⟨S, v, Μ, W, x, m, r, τ, γ, z, I, h1, Χ, Τ⟩ :=
    èï h f Θ κ Ω L Υ ε e a θ Κ Λ g l k C
  refine ⟨S, W, x, m, fun Q ↦ (Ø.1 (I Q)).2.1, ?_, ?_, ?_, ?_⟩
  · intro w N J M q c Δ
    apply âõ h f Ω Δ q r
    intro T K
    have β := z w N
    have α := z J M
    refine ⟨(ŗ χ).1 (β.1 ▸ K), (ŗ χ).1 (β.2 ▸ K), (ŗ χ).1 (α.1 ▸ K),
      (ŗ χ).1 (α.2 ▸ K)⟩
  · have := Ĝ d d; omega
  · omega
  · have := Û 16 E
    have := Û (n - 8) δ
    omega
lemma ãá {t : ℕ} (j : 4 ≤ t) {G : Ð n}
    (K : ¬ Õ G) (y : ἔ t G) (Υ : Fin n)
    {X : Ð n} (k : ∀ A ∈ X, #A = t - 2)
    (f : ∃ Θ : ↥X → Fin (t - 2), ∀ A A' : ↥X, Θ A = Θ A' → A = A' ∨ Disjoint A.1 A'.1)
    (q : #X ≤ n) (C : ↥X) :
    #(ť G X) ≤ t * n.choose 2 + ∑ p ∈ 𝔼 X, 𝔍 G Υ p.1 p.2 +
      (9 * (n * #(ő (ŝ X) (äì G Υ X))) +
        10 * (n * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2))) +
        n * ((t - 2) * (t - 2) * #(ő (ŝ X) (äì G Υ X)))) := by
  have ⟨Θ, κ⟩ := f
  set D := (t - 2) * (t - 2) with N
  set F := äì G Υ X with M
  have a : F ⊆ ť G X := çé G Υ X
  have b := 𝓚 j k K Υ (G := G)
  have ξ : ů (ŝ X) F := b.mono a
  have θ : Ἁ (ŝ X) F := (áî j k y).mono a b
  have m : ∀ u v, u ≠ v → 𝕘 F u v → ∃ w, æí (ŝ X) F s(u, v) w := by
    intro u v l _
    have ⟨w, E⟩ := åñ j k y l (B := X)
    exact ⟨w, ãè a E⟩
  have i : ∀ p ∈ F, ¬ p.2.IsDiag := fun p h ↦ åð p (a h)
  have x : ∀ A, #(ἆ (ŝ X) A) ≤ D := fun A ↦ 𝕌 Θ κ A (k A.1 A.2)
  obtain ⟨χ, c, o, L, -⟩ :=
    𝓏 (äë X) x F i ξ θ m Υ C
  have Ω : ∀ p ∈ χ, 𝕇 G p.1.1 p.2 := fun p h ↦ Ŭ.1 (a (c h))
  have d : ∀ p ∈ χ, ¬ p.2.IsDiag := fun p h ↦ i p (c h)
  have r : ∀ e, Œ (ŝ X) (Ş χ e) ∨ #(Ş χ e) ≤ 2 := by grind
  have z := àê d (áñ j Θ κ r)
  have g : Fintype.card ↥X ≤ n := by rw [ō]; exact q
  have J := Nat.choose_le_choose 2 g
  have I : #(ť G X) ≤ #F + ∑ p ∈ 𝔼 X, 𝔍 G Υ p.1 p.2 := æê G Υ X
  have P : 9 * (Fintype.card ↥X * #(ő (ŝ X) F)) ≤ 9 * (n * #(ő (ŝ X) F)) :=
    Û _ (Ù _ g)
  have O : 10 * (Fintype.card ↥X * D * D) ≤ 10 * (n * D * D) :=
    Û _ (Ù _ (Ù _ g))
  have H : t * n.choose 2 = (t - 2) * n.choose 2 + 2 * n.choose 2 := by
    rw [← add_mul]; congr 1; omega
  omega
lemma ãí (G : Ð n) (X : Ð n) :
    #(ť G X) = ∑ A ∈ X, äç G A := by
  rw [ĥ (f := Prod.fst) (t := Ê) (fun _ _ ↦ Ý _), ← sum_coe_sort X (äç G)]
  apply ö rfl
  intro A _
  rw [äç]
  apply card_bij (fun p _ ↦ p.2)
  · intro p a
    simp at a ⊢
    rw [← a.2]; exact Ŭ.1 a.1
  · grind
  · intro e b
    simp at b
    exact ⟨(A, e), Ø.2 ⟨Ŭ.2 b, rfl⟩, rfl⟩
lemma çî (σ : Ä (Fin n)) (B : Ð n) (f : Ñ n → ℕ) :
    ∑ A ∈ Ÿ σ B, f A = ∑ A ∈ B, f (ţ σ A) :=
  sum_image (fun _A _ _A' _ h ↦ ἐ σ h)

lemma äã (A : Ñ n) : #(𝔉 A A) = n.choose #A := by

  have : 𝔉 A A = (univ.powersetCard #A).image (fun B ↦ (B, B)) := by
    ext ⟨B1, B2⟩
    simp only [𝔅, à, Ü, ò, ä, Prod.mk.injEq, inter_self]
    constructor
    · rintro ⟨a, e, d⟩
      have c : B1 ∩ B2 = B1 := ç ĸ (by omega)
      have b : B1 ∩ B2 = B2 := ç ē (by omega)
      exact ⟨B1, a, rfl, c.symm.trans b⟩
    · grind
  rw [this, Ĉ _ (fun B f h ↦ by simpa using h), Ď,
    ú, è]
lemma åæ (A : Ñ n) (f : Ñ n → ℕ) :
    ∑ P ∈ 𝔉 A A, f P.1 = ∑ B ∈ (univ : Ñ n).powersetCard #A, f B := by

  have : 𝔉 A A = (univ.powersetCard #A).image (fun B ↦ (B, B)) := by
    ext ⟨B1, B2⟩
    simp only [𝔅, à, Ü, ò, ä, Prod.mk.injEq, inter_self]
    constructor
    · rintro ⟨a, e, d⟩
      have c : B1 ∩ B2 = B1 := ç ĸ (by omega)
      have b : B1 ∩ B2 = B2 := ç ē (by omega)
      exact ⟨B1, a, rfl, c.symm.trans b⟩
    · grind
  rw [this, sum_image (fun B _ g _ h ↦ by simpa using h)]
lemma èã {t : ℕ} (e : 4 ≤ t) {G : Ð n} (b : ∀ E ∈ G, #E = t)
    {B0 : Ð n} (a : ∀ A ∈ B0, #A = t - 2) :
    Fintype.card (Ä (Fin n)) * #B0 * (#G * t.choose 2) ≤
      (∑ σ : Ä (Fin n), #(ť G (Ÿ σ B0))) * n.choose (t - 2) := by
  simp_rw [ãí, çî]
  rw [Ī, ŋ, Č (Fintype.card _) #B0, ħ, ĉ B0, ŋ, Ĳ]
  apply â
  intro A d
  have c := áä A A (fun P ↦ äç G P.1)
  simp at c
  rw [äã, a A d, åæ, a A d] at c
  rw [c]
  exact Û _ (çí (by omega) b)
lemma âì {X : Ð n} {p : Ñ n × Ñ n} :
    p ∈ 𝔼 X ↔ p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).Nonempty := by

  simp [𝔼, and_assoc]

lemma èñ {t : ℕ} (f : 4 ≤ t) {G : Ð n} (d : ∀ E ∈ G, #E = t)
    (j : ¬ Õ G) (Υ : Fin n) (g : 4 * t ≤ n)
    {B0 : Ð n} (b : ∀ A ∈ B0, #A = t - 2) :
    ∑ σ : Ä (Fin n), ∑ p ∈ 𝔼 (Ÿ σ B0), 𝔍 G Υ p.1 p.2 ≤
      Fintype.card (Ä (Fin n)) * #(𝔼 B0) * èâ t := by
  rw [ö rfl (fun σ _ ↦ æð σ B0 (fun p ↦ 𝔍 G Υ p.1 p.2))]
  rw [Ī, ħ, Č #(𝔼 B0), ← ħ, ĉ (𝔼 B0),
    ĝ]
  apply â
  intro p e
  rw [âì] at e
  have ⟨l, k, c, a⟩ := e
  have i := áä p.1 p.2 (fun P ↦ 𝔍 G Υ P.1 P.2)
  have h := èí f d j Υ (b _ l) (b _ k) c a g
  have : (∑ σ : Ä (Ç n), 𝔍 G Υ (ţ σ p.1) (ţ σ p.2)) * #(𝔉 p.1 p.2) ≤
      (Fintype.card (Ä (Ç n)) * èâ t * 1) * #(𝔉 p.1 p.2) := by nlinarith
  exact ğ this (î.2 ⟨_, 𝓟 1 p.1 p.2⟩)
lemma çá {t : ℕ} {G : Ð n} (Υ : Fin n)
    {B0 : Ð n} (a : ∀ A ∈ B0, #A = t - 2) :
    (∑ σ : Ä (Fin n), #(ő (ŝ (Ÿ σ B0)) (äì G Υ (Ÿ σ B0)))) * (n - 2 * t) ≤
      Fintype.card (Ä (Fin n)) * #(𝔼 B0) * t := by

  set g : Ñ n × Ñ n → ℕ :=
    fun P ↦ if 𝓢 G Υ (P.1 \ P.2) (P.2 \ P.1) ∈ P.1 ∩ P.2 then 1 else 0 with q
  have b : ∀ σ : Ä (Ç n), #(ő (ŝ (Ÿ σ B0)) (äì G Υ (Ÿ σ B0))) ≤
      ∑ p ∈ 𝔼 B0, g (ţ σ p.1, ţ σ p.2) := by
    intro σ
    refine (èæ G Υ (Ÿ σ B0)).trans ?_
    rw [ā, ← æð σ B0 g]
  have d : ∀ p ∈ 𝔼 B0, (∑ σ : Ä (Ç n), g (ţ σ p.1, ţ σ p.2)) * (n - 2 * t) ≤
      Fintype.card (Ä (Ç n)) * t := by
    intro p j
    rw [âì] at j
    have ⟨i, o, k, e⟩ := j
    have h : #p.1 = #p.2 := by rw [a _ i, a _ o]
    have l : #(p.1 \ p.2) ≤ t := (Ú ð).trans (by rw [a _ i]; omega)
    have m : #(p.1 ∩ p.2) ≤ t := (Ú ĸ).trans (by rw [a _ i]; omega)
    have c : 0 < #(𝔉 p.1 p.2) := î.2 ⟨_, 𝓟 1 p.1 p.2⟩
    have f : (∑ σ : Ä (Ç n), g (ţ σ p.1, ţ σ p.2)) * (n - 2 * t) * #(𝔉 p.1 p.2) ≤ Fintype.card (Ä (Ç n)) * t * #(𝔉 p.1 p.2) := by
      calc _ = (∑ σ : Ä (Ç n), g (ţ σ p.1, ţ σ p.2)) * #(𝔉 p.1 p.2) *
            (n - 2 * t) := by ring
        _ = Fintype.card (Ä (Ç n)) * (∑ P ∈ 𝔉 p.1 p.2, g P) * (n - 2 * t) := by
            rw [(áä p.1 p.2 g)]
        _ ≤ Fintype.card (Ä (Ç n)) * (∑ P ∈ 𝔉 p.1 p.2, g P) *
            (n - 2 * #(p.1 \ p.2)) := Û _ (by omega)
        _ = Fintype.card (Ä (Ç n)) * ((∑ P ∈ 𝔉 p.1 p.2, g P) *
            (n - 2 * #(p.1 \ p.2))) := by ring
        _ ≤ Fintype.card (Ä (Ç n)) * (#(p.1 ∩ p.2) * #(𝔉 p.1 p.2)) :=
            Û _ (èä (G := G) Υ h e)
        _ ≤ Fintype.card (Ä (Ç n)) * (t * #(𝔉 p.1 p.2)) :=
            Û _ (Ù _ m)
        _ = _ := by ring
    exact ğ f c
  calc (∑ σ : Ä (Ç n), #(ő (ŝ (Ÿ σ B0)) (äì G Υ (Ÿ σ B0)))) *
        (n - 2 * t) ≤ (∑ σ : Ä (Ç n), ∑ p ∈ 𝔼 B0, g (ţ σ p.1, ţ σ p.2)) *
        (n - 2 * t) := Ù _ (â (fun σ _ ↦ b σ))
    _ = ∑ p ∈ 𝔼 B0, (∑ σ : Ä (Ç n), g (ţ σ p.1, ţ σ p.2)) * (n - 2 * t) := by
        rw [Ī, ŋ]
    _ ≤ ∑ _p ∈ 𝔼 B0, Fintype.card (Ä (Ç n)) * t := â d
    _ = _ := by rw [õ, ï]; ring
lemma âá (n t : ℕ) (i : 2 ≤ t) (j : t ≤ n) :
    2 * n * (t.choose 2 * (n - 1).choose (t - 1)) =
      t * (n - t + 2) * (n - t + 1) * n.choose (t - 2) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, show s + 2 - 1 = s + 1 by omega]
  have f := Nat.add_one_mul_choose_eq m (s + 1)
  have e := Nat.choose_succ_right_eq (m + 1) (s + 1)
  have d := Nat.choose_succ_right_eq (m + 1) s
  have b : (s + 2).choose 2 * 2 = (s + 2) * (s + 1) := by
    have := Nat.choose_two_right (s + 2)
    have c : 2 ∣ (s + 2) * (s + 2 - 1) := (Nat.even_mul_pred_self _).two_dvd
    rw [this, Nat.div_mul_cancel c]; simp
  have h : m + 1 - (s + 1) = m + 1 - (s + 2) + 1 := by omega
  have g : m + 1 - s = m + 1 - (s + 2) + 2 := by omega
  rw [h] at e
  rw [g] at d
  rw [show m + 1 - (s + 2) + 2 = (m + 1 - (s + 2)) + 2 from rfl]
  let a := m + 1 - (s + 2)
  zify at f e d b ⊢
  linear_combination (2 * ((s + 2).choose 2 : ℤ)) * f +
    (((m + 1).choose (s + 1 + 1) : ℤ) * (s + 1 + 1)) * b +
    ((s + 2 : ℤ) * (s + 1)) * e + ((s + 2 : ℤ) * (a + 1)) * d
lemma åé {t : ℕ} (_ht : 4 ≤ t) {B : Ð n} (e : ∀ A ∈ B, #A = t - 2)
    (κ : ∃ Θ : ↥B → Fin (t - 2), ∀ A a : ↥B, Θ A = Θ a → A = a ∨ Disjoint A.1 a.1) :
    #(𝔼 B) ≤ #B * ((t - 2) * (t - 2)) := by

  have ⟨Θ, κ⟩ := κ
  calc #(𝔼 B) ≤ #((Ê : À ↥B).biUnion (fun A ↦ (ἆ (ŝ B) A).image
        (fun a ↦ (A.1, a.1)))) := by
        apply Ú
        intro p d
        rw [âì] at d
        have ⟨g, f, c, b⟩ := d
        refine ë.2 ⟨⟨p.1, g⟩, Ý _, à.2 ⟨⟨p.2, f⟩, ?_, rfl⟩⟩
        simp [ἆ, ne_eq, Subtype.mk.injEq]
        exact ⟨fun h ↦ c h.symm, b⟩
    _ ≤ ∑ A : ↥B, #((ἆ (ŝ B) A).image (fun a ↦ (A.1, a.1))) := é
    _ ≤ ∑ _A : ↥B, (t - 2) * (t - 2) := â (fun A _ ↦
        ċ.trans (𝕌 Θ κ A (e A.1 A.2)))
    _ = #B * ((t - 2) * (t - 2)) := by rw [õ, ú, ō, ï]
lemma èò {n g e x m c b L : ℕ} (z : 1000 ≤ L) (i : 16 ≤ n) (w : 4 * (b + 1) ≤ n)
    (f : L * c ≤ 6 * (n * n))
    (E : n ≤ g + e * e + 2 + 2 * m + 2 * x) (C : (n - x - 1) * m ≤ 2 * c)
    (B : (n - 8) * x ≤ 16 * c + (n - 8) * b) :
    (n : ℝ) - g ≤ 432 * n / L + (e * e + 2 + 2 * b : ℕ) := by
  have d : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have t : (n : ℝ) / 2 ≤ ((n - 8 : ℕ) : ℝ) := by
    rw [Ģ (by omega)]; push_cast
    have : (16 : ℝ) ≤ n := by exact_mod_cast i
    linarith
  have j : (L : ℝ) * c ≤ 6 * (n * n) := by exact_mod_cast f
  
  have F : (x : ℝ) ≤ 192 * n / L + b := by
    have A : ((n - 8 : ℕ) : ℝ) * x ≤ 16 * c + ((n - 8 : ℕ) : ℝ) * b := by exact_mod_cast B
    have a : (0 : ℝ) < ((n - 8 : ℕ) : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) / 2 := by
        have : (16 : ℝ) ≤ n := by exact_mod_cast i
        linarith
      linarith
    have J : (x : ℝ) ≤ 16 * c / ((n - 8 : ℕ) : ℝ) + b := by
      rw [div_add' _ _ _ a.ne', ă a]; linarith
    have I : 16 * (c : ℝ) / ((n - 8 : ℕ) : ℝ) ≤ 192 * n / L := by
      rw [div_le_div_iff₀ a d]
      have h : (0 : ℝ) ≤ n := by positivity
      nlinarith
    linarith
  
  have v : 4 * ((b : ℝ) + 1) ≤ n := by exact_mod_cast w
  have y : (1000 : ℝ) ≤ L := by exact_mod_cast z
  have p : 192 * (n : ℝ) / L ≤ 192 * n / 1000 := by gcongr
  have q : (x : ℝ) + 1 ≤ n / 2 := by linarith
  have l : x + 1 ≤ n := by
    have : ((x + 1 : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have r : (n : ℝ) / 2 ≤ ((n - x - 1 : ℕ) : ℝ) := by
    rw [Ģ (by omega), Ģ (by omega)]; push_cast; linarith
  
  have G : (m : ℝ) ≤ 24 * n / L := by
    have k : ((n - x - 1 : ℕ) : ℝ) * m ≤ 2 * c := by exact_mod_cast C
    have o : (0 : ℝ) < (n : ℝ) / 2 := by
      have : (16 : ℝ) ≤ n := by exact_mod_cast i
      linarith
    have u : (0 : ℝ) ≤ m := by positivity
    have H : (n : ℝ) / 2 * m ≤ 2 * c := ī (by nlinarith) k
    rw [ă d]
    have h : (0 : ℝ) < n := by linarith
    nlinarith
  have D : (n : ℝ) ≤ g + (e * e + 2 + 2 * b : ℕ) + 2 * m + 2 * x - 2 * b := by
    have : (n : ℝ) ≤ g + e * e + 2 + 2 * m + 2 * x := by exact_mod_cast E
    push_cast; linarith
  have : 432 * (n : ℝ) / L = 2 * (24 * n / L) + 2 * (192 * n / L) := by ring
  linarith
def éé (G : Ð n) (Υ : Fin n) (t : ℕ) (X : Ð n) : ℕ :=
  t * n.choose 2 + ∑ p ∈ 𝔼 X, 𝔍 G Υ p.1 p.2 +
    (9 * (n * #(ő (ŝ X) (äì G Υ X))) +
      10 * (n * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2))) +
      n * ((t - 2) * (t - 2) * #(ő (ŝ X) (äì G Υ X))))

def âó (G : Ð n) (Υ : Fin n) (t : ℕ) (X : Ð n) : ℕ :=
  éé G Υ t X - #(ť G X)

lemma äõ {n t L a N x U d w T z m c e b y : ℝ}
    (Y : 4 ≤ t) (γ : 1 ≤ L) (β : 4 * t ≤ n) (u : 0 ≤ N) (_hcg : 0 ≤ y) (l : 0 ≤ d)
    (h : 0 ≤ c) (q : 0 < b) (M : 0 ≤ U) (I : 16 * t * ((t - 2) * (t - 2)) ≤ a)
    (α : 128 * (2 * t * (t - 2) + 10 * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2)) +
      (t - 2) * (t - 2) * y + (9 + (t - 2) * (t - 2)) * (2 * ((t - 2) * (t - 2)) * t) +
      t * (t - 2) ^ 3) * L ≤ n)
    (g : n - (t - 2) ≤ x)
    (G : T = N * (t * (n * (n - 1) / 2)) + w + (9 * n + n * ((t - 2) * (t - 2))) * d +
      N * (10 * (n * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2)))))
    (σ : d * (n - 2 * t) ≤ N * (n * ((t - 2) * (t - 2))) * t)
    (K : w ≤ N * (n * ((t - 2) * (t - 2))) * y)
    (υ : N * x * (U * c) ≤ z * b)
    (V : 2 * n * (c * e) = t * (n - (t - 2)) * (n - (t - 2) - 1) * b)
    (δ : (1 - 1 / (64 * t * L)) * e ≤ U)
    (p : m * (n * n * a) ≤ L * a * (T - z) + n * n * d) :
    5 * m ≤ N := by
  have j : 0 < n := by linarith
  set k := t - 2; set ε := 1 / (64 * t * L); set Q := t * (n - k) * (n - k - 1) / (2 * n)
  have F : 0 < k := by linarith
  have D : 0 < ε := by positivity
  have B : ε * t * L = 1 / 64 := by dsimp [ε]; field_simp
  have r : d ≤ 2 * N * (k * k) * t :=
    le_of_mul_le_mul_right (by nlinarith [Þ (show n / 2 ≤ n - 2 * t by linarith) l]) j
  have H : c * e = Q * b := by dsimp [Q]; rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]; linarith
  have f : N * (n - k) * ((1 - ε) * Q) ≤ z := le_of_mul_le_mul_right (by
    have v : N * (n - k) * ((1 - ε) * Q) * b = N * (n - k) * (c * ((1 - ε) * e)) := by
      have : (1 - ε) * Q * b = c * ((1 - ε) * e) := by rw [ħ, ← H]; ring
      linear_combination N * (n - k) * this
    have X := Þ (Þ δ h) (ń u (show 0 ≤ n - k by linarith))
    have W := ó (Þ g u) (ń h M)
    linarith) q
  have i : t * (n * (n - 1) / 2) - (n - k) * Q ≤ 2 * t * k * n + t * k ^ 3 := by
    have : t * (n * (n - 1) / 2) - (n - k) * Q =
        t * (3 * k * n ^ 2 - (3 * k ^ 2 + 2 * k) * n + k ^ 2 * (k + 1)) / (2 * n) := by dsimp [Q]; field_simp; ring
    rw [this, ĭ (by positivity)]
    have Γ : k ^ 2 * (k + 1) ≤ 2 * k ^ 3 * n := by
      have E : k + 1 ≤ 2 * k * n := by nlinarith
      have := Þ E (sq_nonneg k); linarith
    have Α : 0 ≤ 2 * k ^ 3 * n - k ^ 2 * (k + 1) := by linarith
    have : 0 ≤ t * (k * n ^ 2 + (3 * k ^ 2 + 2 * k) * n + (2 * k ^ 3 * n - k ^ 2 * (k + 1))) :=
      ń (by linarith) (by positivity)
    linarith
  have C : (n - k) * (ε * Q) ≤ ε * t * (n * n) / 2 := by
    have S : (n - k) * Q ≤ t * (n * n) / 2 := by
      dsimp [Q]; rw [← mul_div_assoc, ĭ (by positivity)]
      have Ε : (n - k) * (n - k - 1) ≤ n * n := mul_le_mul (by linarith) (by linarith) (by linarith) j.le
      have Z : (n - k) * ((n - k) * (n - k - 1)) ≤ n * (n * n) := mul_le_mul (by linarith) Ε (ń (by linarith) (by linarith)) j.le
      have := Þ Z (show 0 ≤ t by linarith); linarith
    have := Þ S D.le; linarith
  set A := 2 * t * k + 10 * (k * k) * (k * k) + k * k * y + (9 + k * k) * (2 * (k * k) * t) + t * k ^ 3
  have o : T - z ≤ N * (ε * t * (n * n) / 2 + A * n) := by
    have v : N * (n - k) * ((1 - ε) * Q) = N * ((n - k) * Q) - N * ((n - k) * (ε * Q)) := by ring
    have R := Þ i u
    have P := Þ C u
    have ς : (9 * n + n * (k * k)) * d ≤ _ := Þ r (by positivity)
    have O := Þ (le_mul_of_one_le_right (show 0 ≤ t * k ^ 3 by positivity) (show 1 ≤ n by linarith)) u
    linarith only [G, f, K, v, R, P, ς, O]
  have J : 0 < a := by nlinarith only [Y, F, I]
  have S : m * (n * n * a) ≤ (N / 5) * (n * n * a) := by
    have v : L * a * (N * (ε * t * (n * n) / 2 + A * n)) =
        N * a * (n * n) * ((ε * t * L) / 2) + N * a * n * (A * L) := by ring
    have X := Þ (show A * L ≤ n / 128 by linarith) (show 0 ≤ N * a * n by positivity)
    have W := Þ (show 2 * (k * k) * t ≤ a / 8 by linarith) (show 0 ≤ n * n * N by positivity)
    have τ : 0 ≤ N * a * (n * n) := by positivity
    have R := Þ o (show 0 ≤ L * a by positivity)
    have P := Þ r (show 0 ≤ n * n by positivity)
    rw [B] at v; linarith only [p, v, X, W, τ, R, P]
  linarith [le_of_mul_le_mul_right S (show 0 < n * n * a by positivity)]
lemma ãñ {n t L h N k D g B b d q r f : ℕ} (K : 4 ≤ t) (x : 1 ≤ L)
    (y : 16 * t * D ≤ h) (v : 4 * t ≤ n)
    (u : 128 * (2 * t * k + 10 * D * D + D * èâ t + (9 + D) * (2 * D * t) + t * k ^ 3) * L ≤ n)
    (P : D = (t - 2) * (t - 2)) (Η : k = t - 2) (c : n - k ≤ g) (o : r ≤ q)
    (w : q = N * (t * n.choose 2) + d + (9 * n + n * D) * b + N * (10 * (n * D * D)))
    (A : b * (n - 2 * t) ≤ N * (n * D) * t) (z : d ≤ N * (n * D) * èâ t)
    (M : N * g * (B * t.choose 2) ≤ r * n.choose k)
    (m : 2 * n * (t.choose 2 * (n - 1).choose (t - 1)) = t * (n - k) * (n - k - 1) * n.choose k)
    (p : 0 < n.choose k)
    (O : (1 - 1 / (64 * t * L : ℝ)) * (((n - 1).choose (t - 1) : ℕ) : ℝ) ≤ (B : ℝ))
    (l : f * (n * n * h) ≤ L * h * (q - r) + n * n * b) :
    5 * f ≤ N := by
  subst P Η
  have a : ((t - 2 : ℕ) : ℝ) = t - 2 := by rw [Ģ (by omega)]; norm_num
  have e : ((n - (t - 2) : ℕ) : ℝ) = n - ((t : ℝ) - 2) := by rw [Ģ (by omega), a]
  have i : ((n - (t - 2) - 1 : ℕ) : ℝ) = n - ((t : ℝ) - 2) - 1 := by rw [Ģ (by omega), e]; norm_num
  have j : ((n - 2 * t : ℕ) : ℝ) = n - 2 * t := by rw [Ģ (by omega)]; push_cast; ring
  have J : (f : ℝ) * (n * n * h) ≤ L * h * ((q : ℝ) - r) + n * n * b := by
    rw [← Ģ o]; exact_mod_cast l
  have I : 16 * (t : ℝ) * ((t - 2) * (t - 2)) ≤ h := by
    rw [← a]; exact_mod_cast y
  have H : 128 * (2 * (t : ℝ) * (t - 2) + 10 * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2)) +
      (t - 2) * (t - 2) * èâ t + (9 + (t - 2) * (t - 2)) * (2 * ((t - 2) * (t - 2)) * t) +
      t * (t - 2) ^ 3) * L ≤ n := by rw [← a]; exact_mod_cast u
  have G : (q : ℝ) = N * (t * (n * (n - 1) / 2)) + d + (9 * n + n * ((t - 2) * (t - 2))) * b +
      N * (10 * (n * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2)))) := by
    rw [← a, ← Nat.cast_choose_two]; exact_mod_cast w
  have F : (b : ℝ) * (n - 2 * t) ≤ N * (n * ((t - 2) * (t - 2))) * t := by rw [← a, ← j]; exact_mod_cast A
  have E : (d : ℝ) ≤ N * (n * ((t - 2) * (t - 2))) * èâ t := by rw [← a]; exact_mod_cast z
  have C : 2 * (n : ℝ) * ((t.choose 2 : ℕ) * ((n - 1).choose (t - 1) : ℕ)) =
      t * (n - (t - 2)) * (n - (t - 2) - 1) * (n.choose (t - 2) : ℕ) := by rw [← i, ← e]; exact_mod_cast m
  exact_mod_cast äõ (by exact_mod_cast K) (by exact_mod_cast x) (by exact_mod_cast v)
    (by positivity) (by positivity) (by positivity) (by positivity) (by exact_mod_cast p) (by positivity)
    I H (show (n : ℝ) - (t - 2) ≤ g by rw [← e]; exact_mod_cast c) G F E (by exact_mod_cast M) C O J
lemma çà {t : ℕ} (q : 4 ≤ t) {G : Ð n} (y : ∀ E ∈ G, #E = t)
    (U : ¬ Õ G) (W : ἔ t G) (Υ : Fin n) {L o : ℕ}
    (O : 1 ≤ L) (Q : 16 * t * ((t - 2) * (t - 2)) ≤ o)
    {B0 : Ð n} (c : ∀ A ∈ B0, #A = t - 2)
    (κ : ∃ Θ : ↥B0 → Fin (t - 2), ∀ A A' : ↥B0, Θ A = Θ A' → A = A' ∨ Disjoint A.1 A'.1)
    (j : #B0 ≤ n) (f : n - (t - 2) ≤ #B0) (m : B0.Nonempty)
    (u : 4 * t ≤ n)
    (I : 128 * (2 * t * (t - 2) + 10 * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2)) +
      (t - 2) * (t - 2) * èâ t + (9 + (t - 2) * (t - 2)) * (2 * ((t - 2) * (t - 2)) * t) +
      t * (t - 2) ^ 3) * L ≤ n)
    (Y : (1 - 1 / (64 * t * L : ℝ)) * (((n - 1).choose (t - 1) : ℕ) : ℝ) ≤ (#G : ℝ)) :
    5 * #((univ : À (Ä (Fin n))).filter (fun σ ↦
      n * n < L * âó G Υ t (Ÿ σ B0) ∨ o < #(ő (ŝ (Ÿ σ B0)) (äì G Υ (Ÿ σ B0))))) ≤
      Fintype.card (Ä (Fin n)) := by
  set N := Fintype.card (Ä (Ç n)) with V
  set D := (t - 2) * (t - 2) with Z
  set k := t - 2 with Η
  let X : Ä (Ç n) → Ð n := fun σ ↦ Ÿ σ B0
  let i : Ä (Ç n) → ℕ := fun σ ↦ #(ő (ŝ (X σ)) (äì G Υ (X σ)))
  let C : Ä (Ç n) → ℕ := fun σ ↦ ∑ p ∈ 𝔼 (X σ), 𝔍 G Υ p.1 p.2
  let P : Ä (Ç n) → ℕ := fun σ ↦ #(ť G (X σ))
  
  have b : ∀ σ, (∀ A ∈ X σ, #A = t - 2) ∧
      (∃ Θ : ↥(X σ) → Ç (t - 2), ∀ A A' : ↥(X σ), Θ A = Θ A' → A = A' ∨ È A.1 A'.1) ∧
      #(X σ) ≤ n ∧ (X σ).Nonempty := by
    intro σ
    refine ⟨𝕋 σ c, äê σ κ, by rw [âñ]; exact j, ?_⟩
    have ⟨A, T⟩ := m
    exact ⟨ţ σ A, Ō _ T⟩
  have x : ∀ σ, P σ ≤ éé G Υ t (X σ) := by
    intro σ
    obtain ⟨γ, β, α, ⟨A, T⟩⟩ := b σ
    exact ãá q U W Υ γ β α ⟨A, T⟩
  
  have v : #((Ê : À (Ä (Ç n))).filter (fun σ ↦
      n * n < L * âó G Υ t (X σ) ∨ o < i σ)) * (n * n * o) ≤
      L * o * ∑ σ, âó G Υ t (X σ) + n * n * ∑ σ, i σ := by
    rw [ĉ, ŋ, sum_filter, ĝ, ĝ, ← ď]
    apply â
    intro σ _
    split_ifs with h
    · rw [Ĳ]
      rcases h with h | h
      · nlinarith
      · have : n * n * o ≤ n * n * i σ := Û _ h.le
        exact ī this (Nat.le_add_left _ _)
    · simp
  have B : #(𝔼 B0) ≤ n * D := (åé q c κ).trans (Ù _ j)
  have g : (∑ σ, i σ) * (n - 2 * t) ≤ N * (n * D) * t :=
    (çá Υ c).trans (Ù _ (Û _ B))
  have e : ∑ σ, C σ ≤ N * (n * D) * èâ t :=
    (èñ q y U Υ u c).trans (Ù _ (Û _ B))
  have M := èã q y c
  
  have J : ∑ σ, âó G Υ t (X σ) = ∑ σ, éé G Υ t (X σ) - ∑ σ, P σ :=
    sum_tsub_distrib _ (fun σ _ ↦ x σ)
  have F : ∀ σ, éé G Υ t (X σ) = t * n.choose 2 + C σ +
      (9 * (n * i σ) + 10 * (n * D * D) + n * (D * i σ)) := fun σ ↦ rfl
  have K : ∑ σ, éé G Υ t (X σ) = N * (t * n.choose 2) + ∑ σ, C σ +
      (9 * n + n * D) * ∑ σ, i σ + N * (10 * (n * D * D)) := by
    rw [ö rfl (fun σ _ ↦ F σ)]
    simp [ď, ← V]
    rw [← ĝ, ← ĝ, ← ĝ, ← ĝ]
    ring
  have w : ∑ σ, P σ ≤ ∑ σ, éé G Υ t (X σ) := â (fun σ _ ↦ x σ)
  have a := âá n t (by omega) (by omega)
  have H : n - t + 2 = n - k := by omega
  have r : n - t + 1 = n - k - 1 := by omega
  rw [H, r] at a
  have z : 0 < n.choose k := Nat.choose_pos (by omega)
  have R : (1 - 1 / (64 * t * L : ℝ)) * (((n - 1).choose (t - 1) : ℕ) : ℝ) ≤ (#G : ℝ) := Y
  show 5 * #((Ê : À (Ä (Ç n))).filter (fun σ ↦
    n * n < L * âó G Υ t (X σ) ∨ o < i σ)) ≤ N
  have S : D = (t - 2) * (t - 2) := by rw [Z, Η]
  have d : N * #B0 * (#G * t.choose 2) ≤ (∑ σ, P σ) * n.choose k := by omega
  have l : 2 * n * (t.choose 2 * (n - 1).choose (t - 1)) =
      t * (n - k) * (n - k - 1) * n.choose k := by rw [Η]; rw [Η] at a; exact a
  clear_value N D k X i C P
  exact ãñ q O Q u I S Η f w K g e d l z R
    (J ▸ v)
lemma âà {α β : Type*} [Â α] [Â β] [Nonempty α] (P : α → β → Prop)
    [∀ a b, Decidable (P a b)]
    (h : ∀ b, 5 * #(univ.filter (fun a ↦ P a b)) ≤ Fintype.card α) :
    ∃ a, 5 * #(univ.filter (fun b ↦ P a b)) ≤ Fintype.card β := by

  by_contra! c
  have d := sum_lt_sum_of_nonempty univ_nonempty (fun a _ ↦ c a)
  have f : ∑ a : α, #(univ.filter (fun b ↦ P a b)) =
      ∑ b : β, #(univ.filter (fun a ↦ P a b)) := by
    simp only [ĉ, sum_filter]; exact Ī
  have e : ∑ b : β, 5 * #(univ.filter (fun a ↦ P a b)) ≤ ∑ _b : β, Fintype.card α :=
    â (fun b _ ↦ h b)
  rw [← ĝ, f, ĝ] at d
  simp only [õ, ú, ï] at d e
  have := lt_of_lt_of_le d e
  rw [Č] at this
  exact lt_irrefl _ this
lemma ãà (c : Ñ n) (k : ℕ) (f : #c = k) :
    #((univ.powersetCard k).filter (fun T : Ñ n ↦ 2 ≤ #(c ∩ T))) ≤
      k * k * n ^ (k - 2) := by
  have d : (univ.powersetCard k).filter (fun T : Ñ n ↦ 2 ≤ #(c ∩ T)) ⊆
      c.offDiag.biUnion (fun p ↦ (univ.powersetCard k).filter
        (fun T : Ñ n ↦ ({p.1, p.2} : Ñ n) ⊆ T)) := by
    intro T j
    rw [Ø] at j
    have ⟨a, i, b, h, e⟩ := Ķ.1 (by omega : 1 < #(c ∩ T))
    rw [ã] at i h
    rw [ë]
    refine ⟨(a, b), Ă.2 ⟨i.1, h.1, e⟩, Ø.2 ⟨j.1, ?_⟩⟩
    intro x g
    simp at g
    rcases g with rfl | rfl
    · grind
    · grind
  calc _ ≤ _ := Ú d
    _ ≤ ∑ p ∈ (Î c), #((univ.powersetCard k).filter
          (fun T : Ñ n ↦ ({p.1, p.2} : Ñ n) ⊆ T)) := é
    _ ≤ ∑ p ∈ (Î c), n ^ (k - 2) := by
        apply â
        intro p l
        have := 𝕩 k ({p.1, p.2} : Ñ n)
        rw [(card_pair (Ă.1 l).2.2)] at this
        convert this using 2
    _ ≤ k * k * n ^ (k - 2) := by
        rw [õ, ï, offDiag_card, f]
        exact Ù _ (ġ _ _)
lemma åà {n k q : ℕ} (Η : 2 ≤ k) (a : 5 * k ^ 3 * (2 * k) ^ (k - 2) + 6 * k ≤ q)
    (b : n ≤ 2 * k * q) : k * (5 * (k * k * n ^ (k - 2)) + 6) ≤ q ^ (k - 1) := by
  have d : n ^ (k - 2) ≤ (2 * k) ^ (k - 2) * q ^ (k - 2) := by
    rw [← ı]; exact û b _
  have e : 1 ≤ q ^ (k - 2) := Nat.one_le_pow _ _ (by omega)
  have c : q ^ (k - 1) = q * q ^ (k - 2) := by
    rw [← pow_succ']; congr 1; omega
  rw [c]
  calc k * (5 * (k * k * n ^ (k - 2)) + 6)
      ≤ k * (5 * (k * k * ((2 * k) ^ (k - 2) * q ^ (k - 2))) + 6 * q ^ (k - 2)) :=
        Û _ (Nat.add_le_add (Û _ (Û _ d))
          (by omega))
    _ = (5 * k ^ 3 * (2 * k) ^ (k - 2) + 6 * k) * q ^ (k - 2) := by ring
    _ ≤ q * q ^ (k - 2) := Ù _ a
lemma åí {M P n : ℕ} (h : M * M * P ≤ n) : M * Nat.sqrt (P * n ^ 3) ≤ n * n := by
  have : (M * Nat.sqrt (P * n ^ 3)) * (M * Nat.sqrt (P * n ^ 3)) ≤ (n * n) * (n * n) := by
    calc (M * Nat.sqrt (P * n ^ 3)) * (M * Nat.sqrt (P * n ^ 3))
        = M * M * (Nat.sqrt (P * n ^ 3) * Nat.sqrt (P * n ^ 3)) := by ring
      _ ≤ M * M * (P * n ^ 3) := Û _ (Nat.sqrt_le (P * n ^ 3))
      _ = (M * M * P) * n ^ 3 := by ring
      _ ≤ n * n ^ 3 := Ù _ h
      _ = (n * n) * (n * n) := by ring
  exact Nat.mul_self_le_mul_self_iff.1 this

lemma åî {n L δ s b : ℕ} (e : 1000 ≤ L) (a : L * δ ≤ n * n) (c : L * s ≤ n * n)
    (d : L * (b + 1) + 40 * b + 100 ≤ n) :
    16 * (4 * δ + (s + 1) + b * n) + (n - 8) * b + 3 * (n - 8) ≤ (n - 8) * n ∧
    L * (4 * δ + (s + 1) + b * n) ≤ 6 * (n * n) := by
  constructor
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    rw [Nat.add_sub_cancel]
    nlinarith
  · nlinarith
end

set_option maxHeartbeats 1600000 in
lemma äâ : éõ := by
  intro t ht γ hγ
  have Ι : 2 ≤ t - 2 := by omega
  have a : 0 < t - 2 := by omega
  have ⟨L, hLdef⟩ : ∃ x, x = ⌈1728 / γ⌉₊ + 1000 := ⟨_, rfl⟩
  have d : 1000 ≤ L := by omega
  have hLγ : 1728 / γ ≤ (L : ℝ) := by have := Nat.le_ceil (1728 / γ); rw [hLdef]; push_cast; linarith
  have ⟨Kα, hKα⟩ : ∃ x, x = 16 * t * ((t - 2) * (t - 2)) := ⟨_, rfl⟩
  have ⟨j2, hj2⟩ : ∃ x, x = Kα * áâ t := ⟨_, rfl⟩
  have ⟨b, hb⟩ : ∃ x, x = j2 * (t - 2) := ⟨_, rfl⟩
  have ⟨c0, hc0⟩ : ∃ x, x = j2 * j2 + 2 + 2 * b := ⟨_, rfl⟩
  have ⟨P, hP⟩ : ∃ x, x = áâ t * (2 + áâ t) := ⟨_, rfl⟩
  have ⟨Cn, hCn⟩ : ∃ x, x = 128 * (2 * t * (t - 2) + 10 * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2)) +
      (t - 2) * (t - 2) * èâ t + (9 + (t - 2) * (t - 2)) * (2 * ((t - 2) * (t - 2)) * t) + t * (t - 2) ^ 3) * L := ⟨_, rfl⟩
  have ⟨q0, hq0⟩ : ∃ x, x = 5 * (t - 2) ^ 3 * (2 * (t - 2)) ^ (t - 2 - 2) + 6 * (t - 2) := ⟨_, rfl⟩
  have ⟨N24, hN24⟩ : ∃ x, x = 24 * (j2 * j2 + 2) := ⟨_, rfl⟩
  have ⟨NLP, hNLP⟩ : ∃ x, x = L * L * P := ⟨_, rfl⟩
  have ⟨NLb, hNLb⟩ : ∃ x, x = L * (b + 1) := ⟨_, rfl⟩
  have ⟨Nq, hNq⟩ : ∃ x, x = (t - 2) * (q0 + 1) := ⟨_, rfl⟩
  refine ⟨1 / (64 * t * L : ℝ), by positivity, Filter.eventually_atTop.2
    ⟨4 * t + Cn + N24 + NLP + NLb + 40 * b + 100 + Nq + ⌈4 * (c0 : ℝ) / γ⌉₊ + 2 * c0 + 1,
     fun n hn G hGu hR hG hL ↦ ?_⟩⟩
  have Μ : 0 < n := by omega
  have hnγ : 4 * (c0 : ℝ) ≤ γ * n := by
    have Α := (ĭ hγ).1 (Nat.le_ceil (4 * (c0 : ℝ) / γ))
    have υ : (⌈4 * (c0 : ℝ) / γ⌉₊ : ℝ) ≤ n := by exact_mod_cast (show ⌈4 * (c0 : ℝ) / γ⌉₊ ≤ n by omega)
    nlinarith
  set q := n / (t - 2) with Λ
  have V : q0 ≤ q := (ľ a).2 (by nlinarith)
  have Ε : 0 < q := by omega
  have Β := Nat.mul_div_le n (t - 2)
  have hnlt : n < (t - 2) * (q + 1) := Nat.lt_mul_div_succ n a
  have N : n ≤ 2 * (t - 2) * q := by grind
  have B : n - (t - 2) ≤ (t - 2) * q := by grind
  set M := #(Ŷ a Ε) / (t - 2) with hM
  have ⟨Zb, hZb⟩ : ∃ x, x = (t - 2) * (t - 2) * n ^ (t - 2 - 2) := ⟨_, rfl⟩
  have Χ : 5 * Zb + 6 ≤ M := by
    have Α := åà Ι (hq0 ▸ V) N; have υ := ãì a Ε
    have h3 := Nat.div_add_mod #(Ŷ a Ε) (t - 2); have h4 := Nat.mod_lt #(Ŷ a Ε) a
    rw [← hZb] at Α; rw [← hM] at h3; by_contra! H
    have : (t - 2) * M + (t - 2) ≤ (t - 2) * (5 * Zb + 6) := by rw [← mul_add_one]; exact Û _ (by omega)
    omega
  let Υ : Fin n := ⟨0, Μ⟩
  let J : Ä (Fin n) → Fin M → Ð n := fun σ β ↦ Ÿ σ (𝒟 Β a Ε β)
  let o : Ä (Fin n) → Fin M → Prop := fun σ β ↦ n * n < L * âó G Υ t (J σ β) ∨ Kα < #(ő (ŝ (J σ β)) (äì G Υ (J σ β)))
  have k : ∀ β : Fin M, (𝒟 Β a Ε β).Nonempty := fun β ↦ î.1 (by rw [𝔈]; positivity)
  have ⟨σ, hσ⟩ := âà o (h := fun β ↦ çà ht (fun E hE ↦ hGu E hE) hR hL Υ (by omega) hKα.ge (B0 := 𝒟 Β a Ε β)
    (fun A C ↦ 𝕚 C) (æç β) (by rw [𝔈]; exact Β) (by rw [𝔈]; exact B) (k β) (by omega) (by rw [← hCn]; omega) hG)
  rw [è] at hσ
  have O : ∀ β, ¬ o σ β → ∃ S : Ð n, ∃ W : Ñ n, S ⊆ J σ β ∧ ((Ë W) → #S = t - 2) ∧
      (∀ w ∈ W, ∀ ε ∈ W, w ≠ ε → ∀ c, æï t G w ε c → ∀ T ∈ S, c ∈ T) ∧ (n : ℝ) - #W ≤ 432 * n / L + (c0 : ℝ) := fun β p ↦ by
    simp [o, not_or, not_lt] at p; have ⟨hβ1, hβ2⟩ := p
    have ⟨A, C⟩ := k β
    have Κ : L * Nat.sqrt (n * áâ t * (2 * (n * n) + n * áâ t * n)) ≤ n * n := by
      rw [show n * áâ t * (2 * (n * n) + n * áâ t * n) = P * n ^ 3 by rw [hP]; ring]; exact åí (by omega)
    have ⟨hV3, hMis⟩ := åî d hβ1 Κ (show L * (b + 1) + 40 * b + 100 ≤ n by omega)
    rw [hb, hj2] at hV3 hMis
    have ⟨S, W, x, m, Α, υ, h3, h4, h5⟩ := ãâ ht hR hL Υ (𝕋 σ fun A C ↦ 𝕚 C)
      (äê σ (æç (Β := Β) (Η := a) (Ε := Ε) β)) (by show #(Ÿ σ (𝒟 Β a Ε β)) ≤ n; rw [âñ, 𝔈]; exact Β)
      ⟨ţ σ A, Ō _ C⟩ hβ2 (âó G Υ t (J σ β)) (show éé G Υ t (J σ β) ≤ #(ť G (J σ β)) + âó G Υ t (J σ β) by unfold âó; omega) (by rw [← hj2, ← hN24]; omega) hV3
    refine ⟨S.map (Function.Embedding.subtype _), W, fun T α ↦ by rcases mem_map.1 α with ⟨T', _, rfl⟩; exact T'.2, by simp_all,
      fun w hw ε Δ l c u T α ↦ by rcases mem_map.1 α with ⟨T', Τ, rfl⟩; exact υ w hw ε Δ l c u T' Τ, ?_⟩
    have := èò d (by omega) (by rw [← hj2, ← hb]; have : 1000 * (b + 1) ≤ L * (b + 1) := Ù _ d; omega) hMis h3 h4 h5
    rw [hc0, hb, hj2]; convert this using 3
  choose! Sf f z δ F Q using O
  let i := {β ∈ (univ : Ñ M) | ¬ o σ β}
  have τ : 4 * M ≤ 5 * #i := by
    have := ü (s := (univ : Ñ M)) (fun β ↦ o σ β); rw [ú, è] at this; dsimp [i]; omega
  have ⟨e, hβ1⟩ : (Ë i) := î.1 (by omega)
  have g : ¬ o σ e := (Ø.1 hβ1).2
  have U : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have h432 : 432 * (n : ℝ) / L ≤ 432 * n / 1000 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast d)
  have R : (f e).Nonempty := î.1 (by
    have := Q e g; have : (2 * c0 + 1 : ℝ) ≤ n := by exact_mod_cast (show 2 * c0 + 1 ≤ n by omega)
    exact_mod_cast (show (0 : ℝ) < #(f e) by nlinarith))
  have ⟨T1, hT1⟩ : (Sf e).Nonempty := î.1 (by have := δ e g R; omega)
  let I : Fin M → Ñ n := fun β ↦ {c ∈ (univ : Ñ n) | ∀ T ∈ Sf β, c ∈ T}
  let Z := {β ∈ i | (f β).Nonempty ∧ 2 ≤ #(I e ∩ I β)}
  have hZc : #Z ≤ Zb := by
    have Ο : ∀ β ∈ Z, ∃ T ∈ Sf β, True := fun β p ↦
      let ⟨T, α⟩ := î.1 (by have := δ β (Ø.1 (Ø.1 p).1).2 (Ø.1 p).2.1; omega); ⟨T, α, trivial⟩
    choose! Tf v _ using Ο
    refine (å Tf (fun β p ↦ by
      have r : β ∈ Z := p; have ΢ := z β (Ø.1 (Ø.1 r).1).2 (v β p)
      rw [ę, Ø, Ü]
      exact ⟨⟨ò _, 𝕋 σ (fun A C ↦ 𝕚 C) _ ΢⟩, (Ø.1 r).2.2.trans (Ú fun c u ↦ by
        rw [ã] at u ⊢; exact ⟨(Ø.1 u.1).2 T1 hT1, (Ø.1 u.2).2 _ (v β p)⟩)⟩)
      fun β p β' r Ρ ↦ by
        by_contra l
        exact á.1 (âð σ (äá (Β := Β) (Η := a) (Ε := Ε) l)) (Ρ ▸ z β (Ø.1 (Ø.1 p).1).2 (v β p))
          (z β' (Ø.1 (Ø.1 r).1).2 (v β' r))).trans (hZb ▸ ãà T1 (t - 2) (𝕋 σ (fun A C ↦ 𝕚 C) T1 (z e g hT1)))
  have ⟨j, hβ2G, hβ2Z⟩ : ∃ j ∈ i, j ∉ Z := by
    by_contra! H; have := Ú H; omega
  have D := (Ø.1 hβ2G).2
  refine ⟨if h : (I e ∩ I j).Nonempty then h.choose else Υ, f e ∩ f j, ?_, ?_⟩
  · have Α := Q e g; have υ := Q j D
    have hu : #(f e ∪ f j) ≤ n := by have := card_le_univ (f e ∪ f j); rwa [è] at this
    have hui := Ē (f e) (f j)
    have hR1 : (#(f e) : ℝ) + #(f j) ≤ n + #(f e ∩ f j) := by exact_mod_cast (show #(f e) + #(f j) ≤ n + #(f e ∩ f j) by omega)
    have hLg : 864 * (n : ℝ) / L ≤ γ * n / 2 := by rw [ĭ U]; rw [ĭ hγ] at hLγ; nlinarith [show (0 : ℝ) ≤ n by positivity]
    have : 432 * (n : ℝ) / L + 432 * n / L = 864 * n / L := by ring
    linarith
  · intro x ς y Γ K; rw [ã] at ς Γ; have ⟨c, u⟩ := hL x y K
    have Y : c ∈ I e := Ø.2 ⟨Ý _, F e g x ς.1 y Γ.1 K c u⟩
    have X : c ∈ I j := Ø.2 ⟨Ý _, F j D x ς.2 y Γ.2 K c u⟩
    have l : (I e ∩ I j).Nonempty := ⟨c, ã.2 ⟨Y, X⟩⟩
    have Ν : #(I e ∩ I j) ≤ 1 := by by_contra h; exact hβ2Z (Ø.2 ⟨hβ2G, ⟨x, ς.2⟩, by omega⟩)
    rw [dif_pos l, ← card_le_one.1 Ν c (ã.2 ⟨Y, X⟩) _ l.choose_spec]; exact u
end

section

lemma 𝓕 {V : Type*} [Ã V] {F : Ô V}
    (d : ¬ Õ F) {v : V} {S T U X : À V}
    (D : v ∉ S) (o : v ∉ T) (C : v ∉ U) (E : T.Nonempty)
    (k : Disjoint S T) (t : Disjoint S U) (e : Disjoint T U)
    (j : Disjoint X S) (i : Disjoint X T) (r : Disjoint X U)
    (J : S ∪ T ∈ F) (H : S ∪ U ∈ F) :
    ¬ (insert v (X ∪ U) ∈ F ∧ insert v (X ∪ T) ∈ F) := by
  rintro ⟨I,G⟩
  have c : v ∉ S ∪ T := by grind
  have b : v ∉ S ∪ U := by grind
  have z : Disjoint (S ∪ T) (insert v (X ∪ U)) := by
    simp [disjoint_insert_right, c,
      j.symm, t, i.symm, e]
  have u : Disjoint (S ∪ U) (insert v (X ∪ T)) := by
    simp [disjoint_insert_right, b,
      j.symm, k, r.symm, e.symm]
  have q : (S ∪ T) ∪ insert v (X ∪ U) = (S ∪ U) ∪ insert v (X ∪ T) := by grind
  have ⟨x, f⟩ := E
  have n : x ∉ S := fun h ↦ á.1 k h f
  have m : x ∉ X := fun h ↦ á.1 i h f
  have g := á.1 e f
  have l : x ≠ v := fun h ↦ o (h ▸ f)
  have y : S ∪ T ≠ S ∪ U := by
    intro h
    have p := h ▸ ą S f
    exact (Ć.1 p).elim n g
  have w : insert v (X ∪ U) ≠ insert v (X ∪ T) := by
    intro h
    have p := h.symm ▸
      Ŋ (ą X f)
    simp [l, m, g] at p
  have a {A B : À V} (hv : v ∉ A) : A ≠ insert v B := by
    intro h
    exact hv (h.symm ▸ ć v B)
  exact d ⟨_, J, _, I, _, H, _, G, z, u, q,
    a c, a b, y, a c,
    (a b).symm, w⟩
lemma 𝒸 {V : Type*} [Ã V] {F : Ô V}
    (d : ¬ Õ F) {v : V} {S T U Y : À V} (k : ℕ)
    (h : v ∉ S) (g : v ∉ T) (f : v ∉ U) (t : T.Nonempty)
    (p : Disjoint S T) (o : Disjoint S U) (n : Disjoint T U)
    (m : Disjoint Y S) (l : Disjoint Y T) (j : Disjoint Y U)
    (w : S ∪ T ∈ F) (u : S ∪ U ∈ F) :
    let P := Y.powersetCard k;
    #P ≤ #{X ∈ P | É v (X ∪ T) ∉ F} + #{X ∈ P | É v (X ∪ U) ∉ F} := by
  let P := Y.powersetCard k
  let b := {X ∈ P | É v (X ∪ T) ∉ F}
  let a := {X ∈ P | É v (X ∪ U) ∉ F}
  have c : P ⊆ b ∪ a := by
    intro X r
    have e := (Ü.1 r).1
    have i := 𝓕 d h g f t p o n
      (m.mono_left e) (l.mono_left e) (j.mono_left e) w u
    by_cases q : É v (X ∪ T) ∈ F
    · grind
    · grind
  exact (Ú c).trans (Ā b a)
lemma Ź {V : Type*} [Ã V] {M Q : Ô V}
    {r i b : ℕ} (j : ∀ A ∈ M, #A = r) (h : ∀ T ∈ Q, #T = i)
    (d : ∀ T ∈ Q, b ≤ 2 * #{A ∈ M | T ⊆ A}) :
    #Q * b ≤ 2 * #M * r.choose i := by
  have c : (∑ T ∈ Q, #{A ∈ M | T ⊆ A}) =
      ∑ A ∈ M, #{T ∈ Q | T ⊆ A} := by
    simp_rw [ā]
    exact Ī
  have a (A : À V) (hA : A ∈ M) :
      #{T ∈ Q | T ⊆ A} ≤ r.choose i := by
    calc
      #{T ∈ Q | T ⊆ A} ≤ #(A.powersetCard i) := by
        apply Ú
        intro T g
        have ⟨e, f⟩ := Ø.1 g
        exact Ü.2 ⟨f, h T e⟩
      _ = r.choose i := by rw [Ď, j A hA]
  calc
    #Q * b = ∑ _ ∈ Q, b := by simp
    _ ≤ ∑ T ∈ Q, 2 * #{A ∈ M | T ⊆ A} := â d
    _ = 2 * ∑ A ∈ M, #{T ∈ Q | T ⊆ A} := by rw [← ĝ, c]
    _ ≤ 2 * ∑ _ ∈ M, r.choose i := Û 2 (â a)
    _ = 2 * #M * r.choose i := by simp [Nat.mul_assoc]
lemma 𝕁 {α : Type*} [Â α] [Ã α]
    (F : À (À α)) {Y T : À α} {v : α} {k i r : ℕ}
    (d : Disjoint Y T) (m : v ∉ Y) (n : v ∉ T)
    (p : #T = i) (f : k + i = r - 1) :
    let P := Y.powersetCard k
    let M := ((univ.erase v).powersetCard (r - 1)).filter fun A ↦ É v A ∉ F;
    #(P.filter fun X ↦ É v (X ∪ T) ∉ F) ≤ #(M.filter fun A ↦ T ⊆ A) := by
  apply å (fun X ↦ X ∪ T)
  · intro X l
    have ⟨j, b⟩ := Ø.1 l
    have ⟨h, a⟩ := Ü.1 j
    have e : X ∪ T ⊆ univ.erase v := by grind
    have c : #(X ∪ T) = r - 1 := by
      rw [ø (disjoint_of_subset_left h d), a, p, f]
    exact Ø.2
      ⟨Ø.2 ⟨Ü.2 ⟨e, c⟩, b⟩,
        subset_union_right⟩
  · intro X l Z o g
    exact disjoint_injOn_union_left T (disjoint_of_subset_left ((Ü.1 (Ø.1 l).1).1) d).symm (disjoint_of_subset_left ((Ü.1 (Ø.1 o).1).1) d).symm g
lemma Š
    {V : Type*} [Â V] [Ã V] {F : Ô V} {v : V}
    {S T U : À V} {t i : ℕ} (K : 1 ≤ i) (A : i ≤ t - 1)
    (L : #S = t - i) (H : #T = i) (G : #U = i)
    (o : v ∉ S) (g : v ∉ T) (f : v ∉ U)
    (w : Disjoint S T) (u : Disjoint S U) (q : Disjoint T U)
    (c : ¬ Õ F) (J : S ∪ T ∈ F) (I : S ∪ U ∈ F) :
    let M := ((univ.erase v).powersetCard (t - 1)).filter (fun E ↦ É v E ∉ F)
    let B := (Fintype.card V - 2 * t).choose (t - 1 - i)
    B ≤ 2 * #{E ∈ M | T ⊆ E} ∨
    B ≤ 2 * #{E ∈ M | U ⊆ E} := by
  let M := ((univ.erase v).powersetCard (t - 1)).filter (fun E ↦ É v E ∉ F)
  let k := t - 1 - i
  let B := (Fintype.card V - 2 * t).choose k
  let D := É v ((S ∪ T) ∪ U)
  let Y := Ê \ D
  have C : Fintype.card V - 2 * t ≤ #Y := by grind
  have b : B ≤ #(Y.powersetCard k) := by
    rw [Ď]
    exact Nat.choose_le_choose k C
  have d : È Y ((S ∪ T) ∪ U) := by
    apply á.2
    intro x z y
    exact (æ.1 z).2 (Ŋ y)
  have ⟨m, j⟩ := č.1 d
  have ⟨p, l⟩ := č.1 m
  have e : v ∉ Y := by grind
  have n : (Ë T) := î.1 (by omega)
  have a := b.trans (𝒸 c k o g f n w u q
    p l j J I)
  have h := a.trans (Nat.add_le_add (𝕁 (r := t) (k := k) F l e g H (by dsimp [k]; omega)) (𝕁 (r := t) (k := k) F j e f G (by dsimp [k]; omega)))
  change B ≤ #{E ∈ M | T ⊆ E} + #{E ∈ M | U ⊆ E} at h
  change B ≤ 2 * #{E ∈ M | T ⊆ E} ∨ B ≤ 2 * #{E ∈ M | U ⊆ E}
  omega
lemma ŭ {n t i m q : ℕ} (w : 4 ≤ t) (x : 6 * t ≤ n)
    (v : i ≤ t - 1)
    (o : q * (n - 2 * t).choose (t - 1 - i) ≤ 2 * m * (t - 1).choose i) :
    q * n ^ (t - 1 - i) ≤ t ^ (2 * t) * m := by
  let r := t - 1
  let k := r - i
  let b := (n - 2 * t).choose k
  have Η : k ≤ r := ġ _ _
  have u : r ≤ t := ġ _ _
  have h : n ≤ 2 * ((n - 2 * t) + 1 - k) := by omega
  have p : ((n - 2 * t) + 1 - k) ^ k ≤ k.factorial * b := by
    rw [← Ĥ]
    exact Nat.pow_sub_le_descFactorial _ _
  have c : n ^ k ≤ 2 ^ k * (k.factorial * b) := by
    calc
      n ^ k ≤ (2 * ((n - 2 * t) + 1 - k)) ^ k := û h k
      _ = 2 ^ k * ((n - 2 * t) + 1 - k) ^ k := by rw [ı]
      _ ≤ 2 ^ k * (k.factorial * b) := Û _ p
  have a : 0 < t := by omega
  have j : 2 * 2 ^ k ≤ t ^ t := by
    calc
      2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
      _ ≤ t ^ (k + 1) := û (by omega) _
      _ ≤ t ^ t := Ĕ a (by dsimp [r] at Η; omega)
  have g := (Nat.factorial_le_pow k).trans (û (Η.trans u) _)
  have d : r.choose i ≤ t ^ i :=
    (ė r i).trans (û u _)
  have e : k.factorial * r.choose i ≤ t ^ t := by
    have l : k + i = r := ň v
    calc
      k.factorial * r.choose i ≤ t ^ k * t ^ i := Ĝ g d
      _ = t ^ r := by rw [← pow_add, l]
      _ ≤ t ^ t := Ĕ a u
  have f : (2 * 2 ^ k) * (k.factorial * r.choose i) ≤ t ^ (2 * t) := by
    calc
      _ ≤ t ^ t * t ^ t := Ĝ j e
      _ = _ := by rw [← pow_add, show t + t = 2 * t by omega]
  calc
    q * n ^ k ≤ q * (2 ^ k * (k.factorial * b)) := Û q c
    _ = (2 ^ k * k.factorial) * (q * b) := by ring
    _ ≤ (2 ^ k * k.factorial) * (2 * m * r.choose i) := Û _ o
    _ = ((2 * 2 ^ k) * (k.factorial * r.choose i)) * m := by ring
    _ ≤ t ^ (2 * t) * m := Ù m f
lemma ŷ {n t i m q : ℕ} (b : 4 ≤ t) (c : 6 * t ≤ n)
    (d : i ≤ t - 1)
    (a : q * (n - 2 * t).choose (t - 1 - i) ≤ 2 * m * (t - 1).choose i) :
    q * n ^ (t - 1 - i) ≤ (4 * t ^ (2 * t)) * m :=
  (ŭ b c d a).trans
    (Ù m (Nat.le_mul_of_pos_left _ (by decide)))
section

variable {V : Type*} [Â V] [Ã V]

def Ů (v : V) (r : ℕ) : Ô V :=
  (Finset.univ.erase v).powersetCard r

def ŕ (F : Ô V) (v : V) (t : ℕ) : Ô V :=
  (Ů v (t - 1)).filter fun E ↦ insert v E ∉ F

def œ (F : Ô V) (v : V) (t i : ℕ) : Ô V :=
  (Ů v i).filter fun T ↦
    (Fintype.card V - 2 * t).choose (t - 1 - i) ≤
      2 * #((ŕ F v t).filter fun E ↦ T ⊆ E)

lemma ἕ (F : Ô V) (v : V) (t : ℕ) :
    (ŕ F v t).IsUniform (t - 1) := by
  intro E a
  exact (Ü.1 (Ø.1 a).1).2
lemma Ū (F : Ô V) (v : V) (t i : ℕ) :
    (œ F v t i).IsUniform i := by
  intro E a
  exact (Ü.1 (Ø.1 a).1).2
lemma 𝒷 {F : Ô V} {t : ℕ} (v : V) (g : Ö F t) :
    #(ŕ F v t) =
      (Fintype.card V - 1).choose (t - 1) - #{E ∈ F | v ∈ E} := by
  let L := Ů v (t - 1)
  have c : #L = (Fintype.card V - 1).choose (t - 1) := by
    simp [L, Ů, ì (Ý v)]
  have a : #{E ∈ L | É v E ∈ F} = #{E ∈ F | v ∈ E} := by
    apply card_nbij' (É v) (fun E ↦ E.erase v)
    · intro E d
      exact Ø.2 ⟨(Ø.1 d).2, ć _ _⟩
    · intro E d
      have ⟨e, f⟩ := Ø.1 d
      refine Ø.2
        ⟨Ü.2 ⟨?_, ?_⟩, by simpa [þ f] using e⟩
      · grind
      · rw [ì f, g E e]
    · intro E d
      apply erase_insert
      intro f
      exact (ÿ.1 (((Ü.1 (Ø.1 d).1).1) f)).1 rfl
    · intro E d
      exact þ (Ø.1 d).2
  have b := ü (s := L) (fun E ↦ É v E ∈ F)
  rw [a, c] at b
  change #{E ∈ L | É v E ∉ F} = _
  omega
lemma ἅ (F : Ô V) (v : V) (t : ℕ) :
    œ F v t (t - 1) = ŕ F v t := by
  ext T
  constructor
  · intro e
    have ⟨b,d⟩ := Ø.1 e
    have a : 0 < #((ŕ F v t).filter (fun E ↦ T ⊆ E)) := by grind
    have ⟨E,h⟩ := î.1 a
    have ⟨c,g⟩ := Ø.1 h
    have f := ç g (by
      rw [ἕ F v t E c, (Ü.1 b).2])
    exact f ▸ c
  · intro e
    have a : 0 < #((ŕ F v t).filter (fun E ↦ T ⊆ E)) :=
      î.2 ⟨T,Ø.2 ⟨e,Subset.refl _⟩⟩
    refine Ø.2 ⟨((Ø.1 e).1), ?_⟩
    simp [Nat.choose_zero_right]
    omega
end

section

variable {V : Type*} [Â V] [Ã V]

def ŵ (F : Ô V) (v : V) (t : ℕ) : À V :=
  (Finset.univ.erase v).filter (fun u ↦ {u} ∈ œ F v t 1)

lemma 𝒧 (F : Ô V) (v : V) (t : ℕ) :
    #(ŵ F v t) = #(œ F v t 1) := by
  apply card_nbij (fun u : V ↦ ({u} : À V))
  · intro u b
    exact (Ø.1 b).2
  · simp
  · intro T a
    obtain ⟨u,rfl⟩ := card_eq_one.1 (Ū F v t 1 T a)
    exact ⟨u, Ø.2 ⟨((Ü.1 (Ø.1 a).1).1) (mem_singleton_self u), a⟩, rfl⟩
lemma ἂ
    {F : Ô V} {v : V} {t : ℕ} (I : 2 ≤ t)
    (c : ¬ Õ F) {S : À V} (D : #S = t - 1) :
    let H := {E ∈ F | v ∉ E}
    let U := ŵ F v t;
    #((univ.filter (fun x ↦ x ∉ S ∧ É x S ∈ H)) \ U) ≤ 1 := by
  let H := {E ∈ F | v ∉ E}
  let U := ŵ F v t
  apply card_le_one_iff.2
  intro x y B p
  by_contra q
  have ⟨B,r⟩ := æ.1 B
  have ⟨p,l⟩ := æ.1 p
  have ⟨w,z⟩ := (Ø.1 B).2
  have ⟨m,n⟩ := (Ø.1 p).2
  have ⟨A,b⟩ := Ø.1 z
  have ⟨o,j⟩ := Ø.1 n
  have C : v ∉ S := fun h ↦ b (Ŋ h)
  have f : x ≠ v := fun h ↦ b (h ▸ ć _ _)
  have d : y ≠ v := fun h ↦ j (h ▸ ć _ _)
  have g : S ∪ ({x} : À V) ∈ F := by simpa [union_comm] using A
  have e : S ∪ ({y} : À V) ∈ F := by simpa [union_comm] using o
  have G := Š (T := ({x} : À V))
    (U := ({y} : À V)) (i := 1) (by omega) (by omega) D (by simp) (by simp)
    C (by simp [Ne.symm f]) (by simp [Ne.symm d])
    (disjoint_singleton_right.2 w) (disjoint_singleton_right.2 m)
    (disjoint_singleton.2 q) c g e
  have a {u : V} (hu : u ≠ v)
      (hcount : (Fintype.card V - 2 * t).choose (t - 1 - 1) ≤
        2 * #((ŕ F v t).filter (fun E ↦ ({u} : À V) ⊆ E))) :
      u ∈ U := by
    have k :=
      ÿ.2 ⟨hu, Ý u⟩
    refine Ø.2 ⟨k, Ø.2 ⟨?_, hcount⟩⟩
    exact Ü.2 ⟨ŀ.2 k, by simp⟩
  exact G.elim (fun h ↦ r (a f h)) (fun h ↦ l (a d h))
end

open Filter
open scoped Topology

lemma 𝕫 (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) * Real.log n →
      4 * c ^ 2 * m ≤ n ^ 2 := by
  have e : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa [mul_one, Ĳ, add_zero, pow_one] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have a : Tendsto
      (fun n : ℕ ↦ (4 * (c : ℝ) ^ 2) * (Real.log n / (n : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero, Function.comp_apply] using (e.comp tendsto_natCast_atTop_atTop).const_mul (4 * (c : ℝ) ^ 2)
  have g :=
    a.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [g, eventually_gt_atTop (0 : ℕ)] with n h f m j
  have d : (0 : ℝ) < n := by exact_mod_cast f
  have i : (4 * (c : ℝ) ^ 2) * Real.log n ≤ n := by
    rw [← mul_div_assoc] at h
    simpa [Ĳ] using (div_lt_iff₀ d).1 h |>.le
  have b : 4 * (c : ℝ) ^ 2 * (m : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  exact_mod_cast b
lemma 𝓓 {r : ℕ} (x : 4 ≤ r) {C B : ℝ} (j : 0 < C) (u : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {n q m : ℝ}, 0 < n → 0 ≤ q → 0 ≤ m →
        q * n ^ (r - 2) ≤ C * m → m ≤ δ * n ^ (r - 1) →
        q ≤ n / (50 * (r : ℝ) ^ (4 * r + 3)) ∧ q ^ (r - 1) ≤ m / B := by
  let k := r - 2
  let A : ℝ := 50 * (r : ℝ) ^ (4 * r + 3)
  let δ : ℝ := min 1 (min (1 / (A * C)) (1 / (B * C ^ (k + 1))))
  have v : 0 < A := by positivity
  have i : 0 < A * C := Ń v j
  have e : 0 < B * C ^ (k + 1) := Ń u (ł j _)
  have p : 0 < δ := by
    exact lt_min (by norm_num) (lt_min (one_div_pos.2 i) (one_div_pos.2 e))
  have d : δ ≤ 1 := ķ _ _
  have o : δ ≤ 1 / (A * C) := (Ġ _ _).trans (ķ _ _)
  have l : δ ≤ 1 / (B * C ^ (k + 1)) := (Ġ _ _).trans (Ġ _ _)
  refine ⟨δ, p, ?_⟩
  intro n q m w Ε y g t
  have Η : k ≠ 0 := by omega
  have h : k + 1 = r - 1 := by dsimp [k]; omega
  have a : q ≤ C * δ * n := by
    apply (mul_le_mul_iff_left₀ (ł w k)).1
    calc
      q * n ^ k ≤ C * m := g
      _ ≤ C * (δ * n ^ (r - 1)) := Þ t j.le
      _ = (C * δ * n) * n ^ k := by rw [← h, pow_succ]; ring
  have f : q ^ (k + 1) ≤ ((C * δ) ^ k * C) * m := by
    calc
      q ^ (k + 1) = q * q ^ k := pow_succ' _ _
      _ ≤ q * (C * δ * n) ^ k :=
        Þ (Ĺ Ε a k) Ε
      _ = (C * δ) ^ k * (q * n ^ k) := by rw [ı]; ring
      _ ≤ (C * δ) ^ k * (C * m) :=
        Þ g (pow_nonneg (ń j.le p.le) _)
      _ = ((C * δ) ^ k * C) * m := by ring
  have c : ((C * δ) ^ k * C) * B ≤ 1 := by
    calc
      ((C * δ) ^ k * C) * B = δ ^ k * (B * C ^ (k + 1)) := by
        rw [ı, pow_succ]
        ring
      _ ≤ δ * (B * C ^ (k + 1)) :=
        ó (pow_le_of_le_one p.le d Η) e.le
      _ ≤ 1 := (ă e).1 l
  constructor
  · apply (ă v).2
    have b := (ă i).1 o
    nlinarith
  · rw [← h]
    apply (ă u).2
    nlinarith
section

open Filter

def 𝕟 (K : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ᶠ n : ℕ in atTop,
    ∀ F : Ð n, Ö F t → ¬ Õ F →
      ∀ (v : Fin n) (U : Ñ n), U ⊆ Finset.univ.erase v →
        let H := {E ∈ F | v ∉ E}
        let m := (n - 1).choose (t - 1) - #{E ∈ F | v ∈ E}
        m ≤ #H →
        (#U : ℝ) ≤ (n : ℝ) / (50 * (t : ℝ) ^ (4 * t + 3)) →
        (#U : ℝ) ^ (t - 1) ≤ (m : ℝ) / ((3 * t * (1 + 2 * K t) : ℕ) : ℝ) →
        (∀ S : Ñ n, #S = t - 1 →
          #((Finset.univ.filter (fun x ↦ x ∉ S ∧ insert x S ∈ H)) \ U) ≤ 1) →
        (m : ℝ) ≤ (n : ℝ) * Real.log n

lemma øø {K : ℕ → ℕ} (a : 𝕟 K) :
    éç := by
  intro t B
  let c := 4 * t ^ (2 * t)
  have L : 0 < c := by grind
  have k : 0 < (c : ℝ) := by exact_mod_cast L
  have l : (0 : ℝ) < ((3 * t * (1 + 2 * K t) : ℕ) : ℝ) := by positivity
  have ⟨δ, G, d⟩ := 𝓓 B k l
  refine ⟨δ,G,?_⟩
  filter_upwards [eventually_ge_atTop (6 * t), a t B,
    𝕫 c] with n J a A
  intro F I f r v
  dsimp only
  intro x
  let S := (n - 1).choose (t - 1)
  let H := {E ∈ F | v ∉ E}
  let M := ŕ F v t
  let U := ŵ F v t
  let m := S - #{E ∈ F | v ∈ E}
  have D : #M = m := by simpa [M,m,S] using 𝒷 v I
  have i := ü (s := F) (v ∈ ·)
  have j : S + (n - 1) / t ≤ #F := r
  have C : m ≤ #H := by
    dsimp only [m]
    rw [Nat.sub_le_iff_le_add, Nat.add_comm, i]
    exact (Nat.le_add_right _ _).trans j
  have y := (ė (n - 1) (t - 1)).trans (û (ġ _ _) _)
  have p : (S : ℝ) ≤ (n : ℝ) ^ (t - 1) := by exact_mod_cast y
  have q : (m : ℝ) ≤ δ * (n : ℝ) ^ (t - 1) :=
    x.trans (Þ p G.le)
  have u : #(œ F v t 1) * (n - 2 * t).choose (t - 1 - 1) ≤
      2 * #M * (t - 1).choose 1 := by
    apply Ź (ἕ F v t) (Ū F v t 1)
    intro T N
    simpa [è] using (Ø.1 N).2
  rw [D] at u
  have Ε := ŷ B J (show 1 ≤ t - 1 by omega) u
  rw [← 𝒧 F v t, show t - 1 - 1 = t - 2 by omega] at Ε
  have g := Ε
  have b : (#U : ℝ) * (n : ℝ) ^ (t - 2) ≤ (c : ℝ) * (m : ℝ) := by
    exact_mod_cast g
  have w : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ⟨o,h⟩ := d w (by positivity) (by positivity) b q
  have e : U ⊆ univ.erase v := Ě _ _
  have z := a F I f v U e C o h
      (fun S O ↦ ἂ (by omega) f O)
  exact A m z
end

section

variable {V : Type*} [Â V] [Ã V]

def ş (F : Ô V) (v : V) (S : À V) (i : ℕ) :
    Ô V :=
  (Ů v i).filter fun T ↦ Disjoint S T ∧ S ∪ T ∈ F ∧ v ∉ S ∪ T

def 𝔾 (F : Ô V) (v : V) (t i : ℕ) : ℕ :=
  (Ů v (t - i)).sup fun S ↦ #(ş F v S i)

lemma Ő {F : Ô V} {v : V} {S T : À V} {i : ℕ} :
    T ∈ ş F v S i ↔
      #T = i ∧ Disjoint S T ∧ S ∪ T ∈ F ∧ v ∉ S ∪ T := by simp [ş, Ů]; grind
lemma 𝓊 {F : Ô V} {v : V} {S : À V} {t i : ℕ}
    (d : #S = t - i) (c : v ∉ S) :
    #(ş F v S i) ≤ 𝔾 F v t i := by
  unfold 𝔾
  apply le_sup (f := fun T ↦ #(ş F v T i))
  exact Ü.2 ⟨fun x b ↦ ÿ.2
    ⟨fun a ↦ c (a ▸ b), Ý _⟩, d⟩
lemma ἑ {F : Ô V} {v : V} {S T W : À V}
    {t i : ℕ} (y : 1 ≤ i) (n : i ≤ t - 1) (B : #S = t - i)
    (g : ¬ Õ F)
    (A : T ∈ ş F v S i \ œ F v t i)
    (z : W ∈ ş F v S i \ œ F v t i) :
    ¬ Disjoint T W := by
  intro r
  have ⟨c, e⟩ := æ.1 A
  have ⟨b, d⟩ := æ.1 z
  have ⟨q, x, u, f⟩ := Ő.1 c
  have ⟨o, w, p, h⟩ := Ő.1 b
  have m : v ∉ S := fun j ↦ f (Ą _ j)
  have l : v ∉ T := fun j ↦ f (ą _ j)
  have k : v ∉ W := fun j ↦ h (ą _ j)
  rcases Š y n B q o m l k
    x w r g u p with a | a
  · exact e (Ø.2 ⟨(Ø.1 c).1, a⟩)
  · exact d (Ø.2 ⟨(Ø.1 b).1, a⟩)
lemma ű {F : Ô V} {v x : V}
    {S : À V} {t i : ℕ}
    (r : 1 ≤ i) (n : i ≤ t) (u : #S = t - i) :
    #((ş F v S i).filter (x ∈ ·)) ≤ 𝔾 F v t (i - 1) := by
  let K := (ş F v S i).filter (x ∈ ·)
  change #K ≤ _
  by_cases Η : (Ë K)
  · have ⟨T₀, b₀⟩ := Η
    have ⟨b₀m, d₀⟩ := Ø.1 b₀
    have ⟨_, f₀, _, j₀⟩ := Ő.1 b₀m
    have l : x ∉ S := fun h ↦ á.1 f₀ h d₀
    have j : v ∉ É x S := by grind
    have a : #(É x S) = t - (i - 1) := by grind
    refine (å (fun T ↦ T.erase x) ?_ ?_).trans
      (𝓊 (F := F) (v := v) a j)
    · intro T g
      have ⟨b, d⟩ := Ø.1 g
      have ⟨p, f, o, e⟩ := Ő.1 b
      have k : É x S ∪ T.erase x = S ∪ T := by grind
      exact Ő.2 ⟨by rw [ì d, p],
        disjoint_insert_left.2 ⟨ĺ x T,
          disjoint_of_subset_right (erase_subset _ _) f⟩,
        k.symm ▸ o, k.symm ▸ e⟩
    · intro T b W q c
      change T.erase x = W.erase x at c
      rw [← þ ((Ø.1 b).2), ← þ ((Ø.1 q).2), c]
  · simp_all
lemma 𝕃 {F : Ô V} {v : V} {S : À V}
    {t i : ℕ} (e : 1 ≤ i) (d : i ≤ t - 1) (f : #S = t - i)
    (a : ¬ Õ F) :
    #(ş F v S i \ œ F v t i) ≤ i * 𝔾 F v t (i - 1) := by
  let K := ş F v S i
  let G := K \ œ F v t i
  change #G ≤ _
  by_cases h : (Ë G)
  · have ⟨T₀, b₀⟩ := h
    let M (x : V) := {T ∈ K | x ∈ T}
    have g : G ⊆ T₀.biUnion M := by
      intro T b
      have ⟨x, c₀, c⟩ := not_disjoint_iff.1
        (ἑ e d f a b₀ b)
      exact ë.2 ⟨x, c₀,
        Ø.2 ⟨(æ.1 b).1, c⟩⟩
    calc
      #G ≤ #(T₀.biUnion M) := Ú g
      _ ≤ ∑ x ∈ T₀, #(M x) := é
      _ ≤ ∑ _x ∈ T₀, 𝔾 F v t (i - 1) :=
        â (fun _ _ ↦ ű e (by omega) f)
      _ = _ := by rw [sum_const_nat (fun _ _ ↦ rfl), ((Ő.1 (æ.1 b₀).1).1)]
  · simp_all
lemma àæ (F : Ô V) (v : V) (t : ℕ) :
    𝔾 F v t 0 ≤ 1 := by
  apply Finset.sup_le
  intro S _
  have a : ş F v S 0 ⊆ {∅} := by grind [ş, Ő]
  simpa using Finset.card_le_card a
lemma áå {F : Ô V} {v : V} {t i : ℕ}
    (e : 1 ≤ i) (b : i ≤ t - 1) (a : ¬ Õ F) :
    𝔾 F v t i ≤ #(œ F v t i) + i * 𝔾 F v t (i - 1) := by
  apply Finset.sup_le
  intro S f
  have c := 𝕃 (v := v) e b (Finset.mem_powersetCard.1 f).2 a
  have d := Finset.card_le_card_sdiff_add_card (s := ş F v S i)
    (t := œ F v t i)
  omega
end

section

variable {V : Type*} [Â V] [Ã V]

lemma 𝔚 {F : Ô V} {v : V} {t n c m : ℕ}
    (o : t ≤ n) (g : ¬ Õ F)
    (w : ∀ j, 1 ≤ j → j ≤ t - 1 →
      #(œ F v t j) * n ^ (t - 1 - j) ≤ c * m)
    {i : ℕ} (u : i ≤ t - 1) :
    𝔾 F v t i * n ^ (t - 1 - i) ≤ i * c * m + t ^ i * n ^ (t - 1 - i) := by
  let A (j : ℕ) := 𝔾 F v t j - t ^ j
  have b (j : ℕ) : 𝔾 F v t j ≤ A j + t ^ j := by
    dsimp [A]
    omega
  have d (j : ℕ) (hj : j ≤ t - 1) : A j * n ^ (t - 1 - j) ≤ j * c * m := by
    induction j with
    | zero =>
      have l := àæ F v t
      have r : A 0 = 0 := by grind
      simp [r]
    | succ j ih =>
      have p : j ≤ t - 1 := by omega
      have e := ih p
      have f := áå (v := v) (show 1 ≤ j + 1 by omega) hj g
      simp at f
      have h : j + 1 ≤ t := by omega
      have x : (j + 1) * t ^ j ≤ t ^ (j + 1) := by
        rw [pow_succ']
        exact Ù _ h
      have q : A (j + 1) ≤ #(œ F v t (j + 1)) + (j + 1) * A j := by
        dsimp [A]
        apply Nat.sub_le_iff_le_add.2
        have a := Û (j + 1) (b j)
        rw [Nat.mul_add] at a
        dsimp [A] at a
        omega
      let k := t - 1 - (j + 1)
      have Η : t - 1 - j = k + 1 := by dsimp [k]; omega
      rw [Η, pow_succ'] at e
      calc
        _ ≤ (#(œ F v t (j + 1)) + (j + 1) * A j) * n ^ k :=
          Ù _ q
        _ = #(œ F v t (j + 1)) * n ^ k + (j + 1) * (A j * n ^ k) := by ring
        _ ≤ c * m + n * (A j * n ^ k) :=
          Nat.add_le_add (w (j + 1) (by omega) hj)
            (Ù _ (h.trans o))
        _ = c * m + A j * (n * n ^ k) := by ring
        _ ≤ c * m + j * c * m := ĳ e _
        _ = _ := by ring
  calc
    _ ≤ (A i + t ^ i) * n ^ (t - 1 - i) := Ù _ (b i)
    _ = A i * n ^ (t - 1 - i) + t ^ i * n ^ (t - 1 - i) := by ring
    _ ≤ _ := Ł (d i u) _
end

lemma 𝒮 {V : Type*} [Ã V] {F : Ô V}
    (k : ¬ Õ F) {S₁ S₂ T U : À V}
    (d : Disjoint S₁ S₂) (i : Disjoint T U) (f : S₁ ≠ S₂) (g : T ≠ U)
    (d₁ : Disjoint S₁ (T ∪ U)) (d₂ : Disjoint S₂ (T ∪ U))
    (u : S₁ ∪ T ∈ F) (t : S₂ ∪ U ∈ F) (r : S₁ ∪ U ∈ F) :
    S₂ ∪ T ∉ F := by
  intro q
  have b : T ⊆ T ∪ U := Finset.subset_union_left
  have a : U ⊆ T ∪ U := Finset.subset_union_right
  have ť₁ {S R : À V} (hSd : È S (T ∪ U)) (hRsub : R ⊆ T ∪ U) :
      (S ∪ R) \ (T ∪ U) = S := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · grind
    · intro o
      exact ⟨Å o, fun p ↦ Finset.disjoint_left.1 hSd o (Finset.mem_union.2 p)⟩
  have ť₂ {S R : À V} (hSd : È S (T ∪ U)) (hRsub : R ⊆ T ∪ U) :
      (S ∪ R) ∩ (T ∪ U) = R := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · grind
    · grind
  have c {S₁' S₂' R₁ R₂ : À V}
      (h₁ : È S₁' (T ∪ U)) (h₂ : È S₂' (T ∪ U))
      (i₁ : R₁ ⊆ T ∪ U) (i₂ : R₂ ⊆ T ∪ U) (hne : S₁' ≠ S₂') :
      S₁' ∪ R₁ ≠ S₂' ∪ R₂ := by
    intro l
    exact hne ((ť₁ h₁ i₁).symm.trans ((Į (fun E ↦ E \ (T ∪ U)) l).trans (ť₁ h₂ i₂)))
  have e {S₁' S₂' R₁ R₂ : À V}
      (h₁ : È S₁' (T ∪ U)) (h₂ : È S₂' (T ∪ U))
      (i₁ : R₁ ⊆ T ∪ U) (i₂ : R₂ ⊆ T ∪ U) (hne : R₁ ≠ R₂) :
      S₁' ∪ R₁ ≠ S₂' ∪ R₂ := by
    intro l
    exact hne ((ť₂ h₁ i₁).symm.trans ((Į (fun E ↦ E ∩ (T ∪ U)) l).trans (ť₂ h₂ i₂)))
  have ⟨d₁T,d₁U⟩ := ĵ.1 d₁
  have ⟨d₂T,d₂U⟩ := ĵ.1 d₂
  have n : È (S₁ ∪ T) (S₂ ∪ U) := by
    simp [Finset.disjoint_union_left, d, d₁U, d₂T.symm, i]
  have m : È (S₁ ∪ U) (S₂ ∪ T) := by
    simp [Finset.disjoint_union_left, d, d₁T, d₂U.symm, i.symm]
  have j : (S₁ ∪ T) ∪ (S₂ ∪ U) = (S₁ ∪ U) ∪ (S₂ ∪ T) := by grind
  exact k ⟨_, u, _, t, _, r, _, q, n, m, j,
    c d₁ d₂ b a f,
    c d₁ d₂ a b f,
    e d₁ d₁ b a g,
    c d₁ d₂ b b f,
    c d₂ d₁ a a f.symm,
    e d₂ d₂ a b g.symm⟩
lemma 𝕑
    {α : Type*} [Ã α] (H : À (À α))
    (m : ∀ E ∈ H, #E = 2)
    (k : ∀ E ∈ H, ∀ F ∈ H, E ≠ F → (E ∩ F).Nonempty) :
    #H ≤ 3 ∨ ∃ x, ∀ E ∈ H, x ∈ E := by

  by_cases D : #H ≤ 3
  · omega
  by_cases i : ∃ x, ∀ E ∈ H, x ∈ E
  · simp_all
  have c {E F : À α} (l : E ∈ H) (B : F ∈ H) (hne : E ≠ F) :
      ∃ x, x ∈ E ∧ x ∈ F := by
    have ⟨x, C⟩ := k E l F B hne
    exact ⟨x, ã.1 C⟩
  have n {E : À α} (l : E ∈ H) {x y : α} (C : x ∈ E) (hy : y ∈ E)
      (hne : x ≠ y) : E = {x, y} := by
    apply (ç ?_ ?_).symm
    · grind
    · grind
  have f {E : À α} (l : E ∈ H) {x : α} (C : x ∈ E) :
      ∃ a, a ≠ x ∧ E = {x, a} := by
    obtain ⟨a, b, A, rfl⟩ := card_eq_two.1 (m E l)
    rcases (show x = a ∨ x = b by simpa using C) with rfl | rfl
    · grind
    · grind
  have ⟨E, l, F, B, T⟩ := Ķ.1 (show 1 < #H by omega)
  have ⟨x, r, q⟩ := c l B T
  have ⟨a, Y, S⟩ := f l r
  have ⟨b, X, R⟩ := f B q
  have A : a ≠ b := by grind
  have j {K : À α} (o : K ∈ H) (e : x ∉ K) : K = {a, b} := by
    have Q : K ≠ E := fun d ↦ e (d.symm ▸ r)
    have P : K ≠ F := fun d ↦ e (d.symm ▸ q)
    have ⟨u, z, N⟩ := c o l Q
    have ⟨v, t, L⟩ := c o B P
    have M := (show u = x ∨ u = a by simpa [S] using N).resolve_left
      (fun d ↦ e (d ▸ z))
    have J := (show v = x ∨ v = b by simpa [R] using L).resolve_left
      (fun d ↦ e (d ▸ t))
    exact n o (M ▸ z) (J ▸ t) A
  have h : ∃ G ∈ H, x ∉ G := by
    by_contra W
    exact i ⟨x, fun K o ↦ not_not.1 (fun e ↦ W ⟨K, o, e⟩)⟩
  have ⟨G, U, p⟩ := h
  have g : H ⊆ ({{x, a}, {x, b}, {a, b}} : À (À α)) := by
    intro K o
    by_cases e : x ∈ K
    · have O : K ≠ G := fun d ↦ p (d ▸ e)
      have ⟨w, V, I⟩ := c o U O
      rcases (show w = a ∨ w = b by simpa [(j U p)] using I) with rfl | rfl
      · grind
      · grind
    · grind
  exact Å ((Ú g).trans card_le_three)
section

variable {V : Type*} [Â V] [Ã V]

omit [Â V] in
lemma àé {S : À V} {z : V} (b : #S = 2)
    (c : z ∈ S) : ∃ x : V, x ≠ z ∧ S = insert z {x} := by
  have a : #(S.erase z) = 1 := by rw [ì c, b]
  have ⟨x,d⟩ := card_eq_one.1 a
  exact ⟨x, (ÿ.1 (d.symm ▸ mem_singleton_self x)).1,
    (þ c).symm.trans (Į (É z) d)⟩
lemma 𝓈 {F : Ô V} {v : V} {t : ℕ}
    {T W U : À V} (R : 4 ≤ t) (O : #T = t - 2) (u : Disjoint T W)
    (j : ¬ Õ F)
    (c : ∀ S : À V, #S = t - 1 →
      #((univ.filter (fun x ↦ x ∉ S ∧ insert x S ∈ {E ∈ F | v ∉ E})) \ U) ≤ 1) :
    let H := {E ∈ F | v ∉ E};
    #((Ů v 2).filter (fun S ↦ È S (T ∪ W) ∧ S ∪ T ∈ H ∧ S ∪ W ∈ H)) ≤ #U + 3 := by

  let H := {E ∈ F | v ∉ E}
  let C := (Ů v 2).filter (fun S ↦ È S (T ∪ W) ∧ S ∪ T ∈ H ∧ S ∪ W ∈ H)
  have b {S : À V} (g : S ∈ C) :
      #S = 2 ∧ È S (T ∪ W) ∧ S ∪ T ∈ H ∧ S ∪ W ∈ H := by
    have ⟨i,l⟩ := Ø.1 g
    exact ⟨(Ü.1 i).2, l⟩
  have m : T ≠ W := by
    intro k
    have ⟨x,w⟩ := î.1 (show 0 < #T by omega)
    exact á.1 u w (k ▸ w)
  have e (S₁ : À V) (h₁ : S₁ ∈ C) (S₂ : À V) (h₂ : S₂ ∈ C) (hne : S₁ ≠ S₂) :
      (S₁ ∩ S₂).Nonempty := by
    by_contra K
    have M := ě.2
      (Ċ.1 K)
    have ⟨_,J₁,h₁T,h₁W⟩ := b h₁
    have ⟨_,J₂,h₂T,h₂W⟩ := b h₂
    exact 𝒮 j M u hne m J₁ J₂
      (Ø.1 h₁T).1 (Ø.1 h₂W).1
      (Ø.1 h₁W).1 (Ø.1 h₂T).1
  change #C ≤ #U + 3
  rcases 𝕑 C (fun S g ↦ (b g).1) e with A | ⟨z,L⟩
  · omega
  by_cases Q : (Ë C)
  · have ⟨S₀,g₀⟩ := Q
    have B : z ∉ T := fun h ↦ á.1 (b g₀).2.1
      (L S₀ g₀) (Ą W h)
    let S := É z T
    have g : #S = t - 1 := by
      dsimp [S]
      rw [ģ B, O]
      omega
    let N := univ.filter (fun x ↦ x ∉ S ∧ É x S ∈ H)
    have o : N ⊆ U ∪ (N \ U) := by simp
    have X :=
      ((Ú o).trans (Ā _ _)).trans (ĳ (c S g) _)
    have d (p : {P : À V // P ∈ C}) : ∃ x, x ≠ z ∧ p.1 = É z {x} :=
      àé (b p.property).1 (L p.1 p.property)
    let f (p : {P : À V // P ∈ C}) := Classical.choose (d p)
    have r (p : {P : À V // P ∈ C}) : f p ≠ z ∧ p.1 = É z {f p} :=
      Classical.choose_spec (d p)
    have a : C.attach.card ≤ #N := by
      apply å f
      · intro p _
        have I : f p ∈ p.1 := by rw [(r p).2]; simp
        have D : f p ∉ T := fun w ↦
          á.1 (b p.property).2.1 I (Ą W w)
        have G : f p ∉ S := by simp [S, (r p).1, D]
        have n : É (f p) S = p.1 ∪ T := by
          rw [(r p).2]
          ext y
          simp [S]
          tauto
        exact Ø.2 ⟨Ý _, G, n ▸ (b p.property).2.2.1⟩
      · intro p _ q _ k
        apply Subtype.ext
        exact (r p).2.trans ((Į (fun x ↦ É z ({x} : À V)) k).trans (r q).2.symm)
    rw [card_attach] at a
    omega
  · simp_all
end

section

variable {V : Type*} [Â V] [Ã V]

def Ţ (F : Ô V) (v : V) (t : ℕ) :
    À (Σ _ : À V × À V, À V) :=
  let Q := œ F v t (t - 2)
  let H := {E ∈ F | v ∉ E}
  ((Q ×ˢ Q).filter (fun p ↦ Disjoint p.1 p.2)).sigma fun p ↦
    (Ů v 2).filter fun S ↦
      Disjoint S (p.1 ∪ p.2) ∧ S ∪ p.1 ∈ H ∧ S ∪ p.2 ∈ H

lemma 𝓅 {F : Ô V} {v : V} {t : ℕ} {U : À V}
    (h : 4 ≤ t) (e : ¬ Õ F)
    (b : ∀ S : À V, #S = t - 1 →
      #((univ.filter (fun x ↦ x ∉ S ∧ insert x S ∈ {E ∈ F | v ∉ E})) \ U) ≤ 1) :
    #(Ţ F v t) ≤ #(œ F v t (t - 2)) ^ 2 * (#U + 3) := by

  unfold Ţ
  rw [İ]
  let Q := œ F v t (t - 2)
  let a := (Q ×ˢ Q).filter (fun p ↦ È p.1 p.2)
  have c : #a ≤ #Q ^ 2 := by
    simpa [a, pow_two] using card_filter_le (s := Q ×ˢ Q) (fun p ↦ È p.1 p.2)
  have d (p : À V × À V) (hp : p ∈ a) :
      #((Ů v 2).filter (fun S ↦
         È S (p.1 ∪ p.2) ∧ (S ∪ p.1) ∈ {E ∈ F | v ∉ E} ∧
           (S ∪ p.2) ∈ {E ∈ F | v ∉ E})) ≤ #U + 3 := by
    have ⟨g, f⟩ := Ø.1 hp
    exact 𝓈 h (Ū F v t (t - 2) p.1
      (í.1 g).1) f e b
  calc
    _ ≤ ∑ _p ∈ a, (#U + 3) := â d
    _ = #a * (#U + 3) := sum_const_nat (fun _ _ ↦ rfl)
    _ ≤ _ := Ù _ c
end

section

variable {V : Type*} [Â V] [Ã V]

def ź (F : Ô V) (v : V) (t : ℕ) (S : À V) (i : ℕ) :
    Ô V :=
  (ş F v S i).filter fun T ↦ T ∈ œ F v t i

def ū (F : Ô V) (v : V) (t : ℕ) (S : À V) (i : ℕ) :
    À (À V × À V) :=
  let K := ź F v t S i
  (K ×ˢ K).filter fun p ↦ Disjoint p.1 p.2

lemma 𝕞 {F : Ô V} {v : V} {t i : ℕ}
    {S : À V} (r : 1 ≤ i) (h : i ≤ t) (w : #S = t - i) :
    let K := ź F v t S i
    (#K : ℝ) ^ 2 - (t : ℝ) * (𝔾 F v t (i - 1) : ℝ) * (#K : ℝ) ≤
      (#(ū F v t S i) : ℝ) := by
  let K := ź F v t S i
  let Δ := 𝔾 F v t (i - 1)
  let a (T : À V) := K.filter fun W ↦ ¬ È T W
  have q : K ⊆ ş F v S i := Ě _ _
  have b (T : À V) (n : T ∈ K) : #(a T) ≤ i * Δ := by
    let C (x : V) := K.filter fun W ↦ x ∈ W
    have e : a T ⊆ T.biUnion C := by
      intro W u
      have ⟨m, j⟩ := Ø.1 u
      have ⟨x, l, k⟩ := not_disjoint_iff.1 j
      exact ë.2 ⟨x, l, Ø.2 ⟨m, k⟩⟩
    have y (x : V) : #(C x) ≤ Δ :=
      (Ú (filter_subset_filter (x ∈ ·) q)).trans
        (ű r h w)
    calc
      #(a T) ≤ #(T.biUnion C) := Ú e
      _ ≤ #T * Δ := card_biUnion_le_card_mul T C Δ (fun x _ ↦ y x)
      _ = i * Δ := by rw [((Ő.1 (q n)).1)]
  let f := (K ×ˢ K).filter fun p ↦ ¬ È p.1 p.2
  let B (T : À V) := (a T).image fun W ↦ (T, W)
  have c : f ⊆ K.biUnion B := by grind
  have o : #f ≤ t * Δ * #K := by
    calc
      #f ≤ #(K.biUnion B) := Ú c
      _ ≤ #K * (i * Δ) := card_biUnion_le_card_mul K B (i * Δ)
        (fun T n ↦ ċ.trans (b T n))
      _ ≤ #K * (t * Δ) := Û _ (Ù _ h)
      _ = _ := Nat.mul_comm _ _
  have d := ü (s := K ×ˢ K)
    (fun p ↦ È p.1 p.2)
  change #(ū F v t S i) + #f = #(K ×ˢ K) at d
  rw [Đ] at d
  have g : #K ^ 2 ≤ #(ū F v t S i) + t * Δ * #K := by nlinarith
  apply (sub_le_iff_le_add).2
  exact_mod_cast g
end

section

variable {V : Type*} [Â V] [Ã V]

def Ų (F : Ô V) (v : V) (t : ℕ) (u : V) :
    Ô V :=
  ş F v {u} (t - 1) \ œ F v t (t - 1)

def ž (F : Ô V) (v : V) (t : ℕ) (u x : V) :
    Ô V :=
  (Ų F v t u).filter (fun T ↦ x ∈ T)

lemma äà {F : Ô V} {v u : V} {t : ℕ} {T₀ : À V}
    (f : 4 ≤ t) (b : ¬ Õ F) (d₀ : T₀ ∈ Ų F v t u) :
    #(Ų F v t u) ≤ ∑ x ∈ T₀, #(ž F v t u x) := by
  have c : Ų F v t u ⊆ T₀.biUnion (ž F v t u) := by
    intro T d
    have a := ἑ (show 1 ≤ t - 1 by omega) (le_refl (t - 1))
      (show #({u} : À V) = t - (t - 1) by simp; omega) b d₀ d
    have ⟨x, e₀, e⟩ := not_disjoint_iff.1 a
    exact ë.2 ⟨x, e₀, Ø.2 ⟨d, e⟩⟩
  exact (Ú c).trans é
lemma 𝓡 {F : Ô V} {v u x : V} {t : ℕ} (i : 4 ≤ t) :
    #(ž F v t u x) ≤ #(ş F v (insert x {u}) (t - 2)) := by
  apply å (fun T ↦ T.erase x)
  · intro T b
    have ⟨g, h⟩ := Ø.1 b
    have ⟨k, j, e, d⟩ := Ő.1 (æ.1 g).1
    have c : É x ({u} : À V) ∪ T.erase x = {u} ∪ T := by grind
    refine Ő.2 ⟨?_, ?_, c.symm ▸ e, c.symm ▸ d⟩
    · grind
    · simp_all
  · intro T b W f a
    change T.erase x = W.erase x at a
    rw [← þ ((Ø.1 b).2), ← þ ((Ø.1 f).2), a]
lemma 𝔸 {F : Ô V} {v u x : V} {t : ℕ}
    (f : 4 ≤ t) (e : x ≠ u) (b : ¬ Õ F) :
    #(ž F v t u x) ≤ #(ź F v t (insert x {u}) (t - 2)) +
        t * 𝔾 F v t (t - 3) := by
  let S : À V := É x {u}
  let L := ş F v S (t - 2)
  let Q := œ F v t (t - 2)
  have g : #S = t - (t - 2) := by grind
  have a := 𝕃 (v := v) (show 1 ≤ t - 2 by omega)
    (show t - 2 ≤ t - 1 by omega) g b
  have h : t - 2 - 1 = t - 3 := by omega
  rw [h] at a
  have c : #{T ∈ L | T ∈ Q} + #(L \ Q) = #L := by
    rw [show L \ Q = {T ∈ L | T ∉ Q} by ext T; simp]
    exact ü (s := L) _
  change #(L \ Q) ≤ (t - 2) * 𝔾 F v t (t - 3) at a
  have d := a.trans (Ù (𝔾 F v t (t - 3)) (ġ t 2))
  have i := 𝓡 (F := F) (v := v) (u := u) (x := x) f
  change #(ž F v t u x) ≤ #L at i
  change #(ž F v t u x) ≤ #{T ∈ L | T ∈ Q} +
    t * 𝔾 F v t (t - 3)
  omega
lemma 𝓌 {F : Ô V} {v u : V} {t : ℕ}
    {T₀ : À V} (z₀ : T₀ ∈ Ų F v t u) :
    (∑ x ∈ T₀, #(ū F v t (insert x {u}) (t - 2))) ≤ #((Ţ F v t).filter (fun p ↦ u ∈ p.2)) := by
  let L (x : V) := ū F v t (insert x {u}) (t - 2)
  let Q := œ F v t (t - 2)
  let f (a : Σ _ : V, À V × À V) :
      Σ _ : À V × À V, À V := ⟨a.2, insert a.1 {u}⟩
  have j : ∀ x ∈ T₀, x ≠ u := by
    intro x e b
    obtain ⟨_, m, _, _⟩ := Ő.mp (æ.mp z₀).1
    exact á.mp m (by simp) (b ▸ e)
  rw [← İ]
  apply å f
  · rintro ⟨x, T, W⟩ ha
    obtain ⟨e, I⟩ := ĕ.mp ha
    obtain ⟨i, m⟩ := Ø.mp I
    obtain ⟨z, K⟩ := í.mp i
    obtain ⟨w, r⟩ := Ø.mp z
    obtain ⟨o, n⟩ := Ø.mp K
    obtain ⟨_, C, l, d⟩ := Ő.mp w
    obtain ⟨_, B, k, h⟩ := Ő.mp o
    let S : À V := insert x {u}
    have c : S ⊆ univ.erase v := by
      intro y E
      refine ÿ.mpr ⟨?_, Ý _⟩
      rintro rfl
      exact d (Ą _ E)
    have D : #S = 2 := by simp [S, j x e]
    have A := Ü.mpr ⟨c, D⟩
    apply Ø.mpr
    refine ⟨?_, by simp [f]⟩
    apply ĕ.mpr
    exact ⟨Ø.mpr ⟨í.mpr ⟨r, n⟩, m⟩,
      Ø.mpr ⟨A, č.mpr ⟨C, B⟩,
        Ø.mpr ⟨l, d⟩, Ø.mpr ⟨k, h⟩⟩⟩
  · rintro ⟨x,p⟩ e ⟨y,q⟩ E b
    have H : p = q := Į Sigma.fst b
    have J : (insert x {u} : À V) = insert y {u} := Į
      (fun a : Σ _ : À V × À V, À V ↦ a.2) b
    have g := J ▸ ć x {u}
    have G : x = y := by aesop
    subst y
    subst q
    rfl
end

section

lemma 𝓜 {g k a b : ℝ} (f : 0 ≤ g) (h : 0 ≤ b) (i : 0 ≤ a)
    (c : g ≤ k + b) (e : k ^ 2 - b * k ≤ a) :
    g ^ 2 - 3 * b * g ≤ a := by
  by_cases d : g ≤ 2 * b
  · nlinarith
  · nlinarith
lemma ἀ {ι : Type*} (s : À ι) (g : ι → ℝ)
    {r d : ℝ} (e : 0 < r) (f : 0 ≤ d) (c : (#s : ℝ) ≤ r)
    (b : d ≤ ∑ i ∈ s, g i) :
    d ^ 2 / r ≤ ∑ i ∈ s, (g i) ^ 2 := by
  have a : (∑ i ∈ s, g i) ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, (g i) ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) g
  apply (ĭ e).2
  calc
    d ^ 2 ≤ (∑ i ∈ s, g i) ^ 2 := Ĺ f b _
    _ ≤ (#s : ℝ) * ∑ i ∈ s, (g i) ^ 2 := a
    _ ≤ r * ∑ i ∈ s, (g i) ^ 2 :=
      ó c (sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = (∑ i ∈ s, (g i) ^ 2) * r := Č _ _
lemma 𝒝 {ι : Type*} (s : À ι) (g k a : ι → ℝ)
    {r d b : ℝ} (p : 0 < r) (o : 0 ≤ d) (q : 0 ≤ b)
    (e : (#s : ℝ) ≤ r) (h : d ≤ ∑ i ∈ s, g i)
    (n : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ d) (t : ∀ i ∈ s, 0 ≤ a i)
    (c : ∀ i ∈ s, g i ≤ k i + b)
    (f : ∀ i ∈ s, (k i) ^ 2 - b * k i ≤ a i) :
    d ^ 2 / r - 3 * b * r * d ≤ ∑ i ∈ s, a i := by
  have m : (∑ i ∈ s, g i) ≤ r * d := by
    calc
      (∑ i ∈ s, g i) ≤ ∑ _i ∈ s, d := â fun i l ↦ (n i l).2
      _ = (#s : ℝ) * d := by simp
      _ ≤ r * d := ó e o
  have j : 3 * b * (∑ i ∈ s, g i) ≤ 3 * b * (r * d) :=
    Þ m (by positivity)
  calc
    d ^ 2 / r - 3 * b * r * d ≤ (∑ i ∈ s, (g i) ^ 2) - 3 * b * (∑ i ∈ s, g i) := by
      rw [ħ (3 * b) r d]
      exact sub_le_sub (ἀ s g p o e h) j
    _ = ∑ i ∈ s, ((g i) ^ 2 - 3 * b * g i) := by rw [sum_sub_distrib, ĝ]
    _ ≤ ∑ i ∈ s, a i := â fun i l ↦
      𝓜 (n i l).1 q (t i l) (c i l) (f i l)
lemma 𝓛 {ι : Type*} (s : À ι) (d a : ι → ℝ)
    {r n m Δ p : ℝ} (q : 0 < r) (t : 0 < n) (o : 0 ≤ m)
    (k : (#s : ℝ) ≤ n)
    (f : m / (3 * r) ≤ ∑ i ∈ s, d i)
    (l : 6 * r ^ 3 * n * Δ ≤ ∑ i ∈ s, d i)
    (h : ∀ i ∈ s, (d i) ^ 2 / r - 3 * r ^ 2 * Δ * d i ≤ a i)
    (g : ∑ i ∈ s, a i ≤ 2 * p) :
    m ^ 2 / (36 * r ^ 3 * n) ≤ p := by
  let D := ∑ i ∈ s, d i
  have u := (div_nonneg o (by positivity)).trans f
  have ω := ἀ s d t u k (le_refl D)
  have b : D ^ 2 / (r * n) ≤ (∑ i ∈ s, (d i) ^ 2) / r := by
    rw [Č r n, ← div_div]
    exact div_le_div_of_nonneg_right ω q.le
  have e : D ^ 2 / (r * n) - 3 * r ^ 2 * Δ * D ≤ 2 * p := by
    calc
      _ ≤ (∑ i ∈ s, (d i) ^ 2) / r - 3 * r ^ 2 * Δ * D :=
        sub_le_sub_right b _
      _ = ∑ i ∈ s, ((d i) ^ 2 / r - 3 * r ^ 2 * Δ * d i) := by
        rw [sum_sub_distrib, sum_div, ← ĝ]
      _ ≤ ∑ i ∈ s, a i := â h
      _ ≤ 2 * p := g
  have j : 3 * r ^ 2 * Δ * D ≤ D ^ 2 / (2 * r * n) := by
    apply (ă (by positivity)).2
    nlinarith
  have c : D ^ 2 / (4 * r * n) ≤ p := by
    have w : D ^ 2 / (r * n) = 2 * (D ^ 2 / (2 * r * n)) := by field_simp
    have v : D ^ 2 / (2 * r * n) = 2 * (D ^ 2 / (4 * r * n)) := by field_simp; norm_num
    linarith only [e, j, w, v]
  calc
    m ^ 2 / (36 * r ^ 3 * n) = (m / (3 * r)) ^ 2 / (4 * r * n) := by field_simp; ring
    _ ≤ D ^ 2 / (4 * r * n) := div_le_div_of_nonneg_right
      (Ĺ (div_nonneg o (by positivity)) f _) (by positivity)
    _ ≤ p := c
lemma 𝔎 {r n m C B Δ D : ℝ} (j : 0 < r) (g : 0 < n)
    (h : 0 ≤ m) (c : 36 * r ^ 4 * C ≤ n) (f : 36 * r ^ 4 * B ≤ Real.log n)
    (d : n * Real.log n ≤ m) (e : Δ ≤ C * m / n ^ 2 + B)
    (i : m / (3 * r) ≤ D) :
    6 * r ^ 3 * n * Δ ≤ D := by
  have b : 36 * r ^ 4 * C * (m / n) ≤ m := by
    calc
      _ ≤ n * (m / n) := ó c (div_nonneg h g.le)
      _ = m := by field_simp
  have a : 36 * r ^ 4 * B * n ≤ m := by nlinarith
  calc
    6 * r ^ 3 * n * Δ ≤ 6 * r ^ 3 * n * (C * m / n ^ 2 + B) :=
      Þ e (by positivity)
    _ = (36 * r ^ 4 * C * (m / n) + 36 * r ^ 4 * B * n) / (6 * r) := by
      field_simp
      ring
    _ ≤ (m + m) / (6 * r) := div_le_div_of_nonneg_right
      (Ŏ b a) (by positivity)
    _ = m / (3 * r) := by field_simp; ring
    _ ≤ D := i
open Filter

lemma 𝕗 {r : ℝ} (h : 0 < r) (C B : ℝ) :
    ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n ∧
      ∀ {m Δ D : ℝ}, 0 ≤ m → (n : ℝ) * Real.log n ≤ m →
        Δ ≤ C * m / (n : ℝ) ^ 2 + B → m / (3 * r) ≤ D →
        6 * r ^ 3 * (n : ℝ) * Δ ≤ D := by
  have a : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [a.eventually_gt_atTop 0, a.eventually_ge_atTop (36 * r ^ 4 * C),
    (Real.tendsto_log_atTop.comp a).eventually_ge_atTop (36 * r ^ 4 * B)] with n f d e
  exact ⟨f, fun i b g c ↦ 𝔎 h f i d e b g c⟩
end

lemma 𝕤 {α : Type*} [Ã α]
    (H M : À (À α)) (U : À α) (r : ℕ)
    (n : ∀ E ∈ H, #E = r)
    (l : ∀ (S : À α), #S = r - 1 → ∀ x y : α,
      x ∉ U → y ∉ U → x ∉ S → y ∉ S →
      insert x S ∈ H → insert y S ∈ H → x = y) :
    let B := ∑ E ∈ H, #{x ∈ E | E.erase x ∉ M}
    let Z := {E ∈ H | E ⊆ U}
    2 * #H ≤ 2 * B + #M + (#U).choose (r - 1) + 2 * #Z := by

  let a := {E ∈ H | ∀ x ∈ E, E.erase x ∈ M}
  let f : À (Σ _ : À α, α) :=
    H.sigma (fun E ↦ {x ∈ E | E.erase x ∉ M})
  let g : À (Σ _ : À α, α) := a.sigma (fun E ↦ E \ U)
  let b := {E ∈ a | #(E \ U) = 1}
  let c := {E ∈ a | E ⊆ U}
  have β : #H ≤ #a + #f := by
    have t : H ⊆ a ∪ f.image Sigma.fst := by
      intro E e
      by_cases d : ∀ x ∈ E, E.erase x ∈ M
      · grind
      · push Not at d
        obtain ⟨x, m, W⟩ := d
        have k : (⟨E, x⟩ : Σ _ : À α, α) ∈ f :=
          ĕ.mpr ⟨e, Ø.mpr ⟨m, W⟩⟩
        exact ą _ (à.mpr ⟨_, k, rfl⟩)
    exact (Ú t).trans
      ((Ā _ _).trans (ĳ ċ _))
  have j {E G : À α} {x y : α} (e : E ∈ H) (z : G ∈ H)
      (m : x ∈ E \ U) (A : y ∈ G \ U) (q : E.erase x = G.erase y) :
      x = y ∧ E = G := by
    obtain ⟨F, N⟩ := æ.mp m
    obtain ⟨L, K⟩ := æ.mp A
    have v : insert x (E.erase x) = E := þ F
    have u : insert y (E.erase x) = G := by rw [q, þ L]
    have O : y ∉ E.erase x := by grind
    have w : #(E.erase x) = r - 1 := by rw [ì F, n E e]
    have C := l (E.erase x) w x y N K (ĺ _ _) O
      (v.symm ▸ e) (u.symm ▸ z)
    exact ⟨C, v.symm.trans (C ▸ u)⟩
  have R : #g ≤ #M := by
    apply å (fun p ↦ p.1.erase p.2)
    · intro p V
      obtain ⟨e, m⟩ := ĕ.mp V
      exact (Ø.mp e).2 _ (æ.mp m).1
    · rintro ⟨E, x⟩ ha ⟨G, y⟩ hb q
      obtain ⟨e, m⟩ := ĕ.mp ha
      obtain ⟨z, A⟩ := ĕ.mp hb
      obtain ⟨rfl, rfl⟩ := j (Ø.mp e).1 (Ø.mp z).1 m A q
      rfl
  have I : #b ≤ (#U).choose (r - 1) := by
    rw [← Ď]
    have o {E : À α} (e : E ∈ b) :
        ∃ x ∈ E \ U, E.erase x = E ∩ U := by
      obtain ⟨x, m⟩ := card_eq_one.mp (Ø.mp e).2
      have D : x ∈ E \ U := by grind
      refine ⟨x, D, ?_⟩
      ext y
      simp
      constructor
      · grind
      · grind
    apply å (fun E ↦ E ∩ U)
    · intro E e
      obtain ⟨x, m, q⟩ := o e
      exact Ü.mpr ⟨ē, by
        change #(E ∩ U) = r - 1
        rw [← q, ì (æ.mp m).1,
          n E (Ø.mp (Ø.mp e).1).1]⟩
    · intro E e G z P
      obtain ⟨x, m, Y⟩ := o e
      obtain ⟨y, A, X⟩ := o z
      exact (j (Ø.mp (Ø.mp e).1).1
        (Ø.mp (Ø.mp z).1).1 m A (Y.trans (P.trans X.symm))).2
  have J : #c ≤ #{E ∈ H | E ⊆ U} := by
    apply Ú
    intro E e
    exact Ø.mpr ⟨(Ø.mp (Ø.mp e).1).1, (Ø.mp e).2⟩
  have d : 2 * #a ≤ #g + #b + 2 * #c := by
    change _ ≤ #(a.sigma (fun E ↦ E \ U)) + _ + _
    rw [İ]
    have h : #b = ∑ E ∈ a, if #(E \ U) = 1 then 1 else 0 := by
      exact ā _ _
    have i : #c = ∑ E ∈ a, if E ⊆ U then 1 else 0 := by
      exact ā _ _
    rw [h, i, ĝ, ← ď,
      ← ď]
    calc
      2 * #a = ∑ _ ∈ a, 2 := by simp [Č]
      _ ≤ _ := by
        apply â
        intro E _
        by_cases T : E ⊆ U
        · grind
        have Q : 0 < #(E \ U) := by
          apply î.mpr
          exact sdiff_nonempty.mpr T
        by_cases γ : #(E \ U) = 1
        · grind
        · omega
  have k : #f = ∑ E ∈ H, #{x ∈ E | E.erase x ∉ M} :=
    İ _ _
  omega
lemma 𝒹 {α : Type*} [Ã α]
    (H M : À (À α)) (U : À α) (r : ℕ) (g : 3 ≤ r)
    (e : ∀ E ∈ H, #E = r)
    (b : ∀ (S : À α), #S = r - 1 → ∀ x y : α,
      x ∉ U → y ∉ U → x ∉ S → y ∉ S →
      insert x S ∈ H → insert y S ∈ H → x = y)
    (c : (2 * r - 1) * #M ≤ 2 * r * #H)
    (d : 3 * r * ((#U).choose (r - 1) + 2 * #{E ∈ H | E ⊆ U}) ≤ #M) :
    #M ≤ 3 * r * ∑ E ∈ H, #{x ∈ E | E.erase x ∉ M} := by
  have f := 𝕤 H M U r e b
  dsimp at f
  have a : 2 * r * #M ≤ 2 * r * #H + #M := by
    rw [Nat.sub_mul, Nat.one_mul] at c
    omega
  nlinarith only [(Û (3 * r) f), (Û 3 a), d, (Ù #M g)]
lemma 𝕐 {α : Type*} [Ã α]
    (H M : À (À α)) (U : À α) (r C : ℕ) (g : 3 ≤ r)
    (e : ∀ E ∈ H, #E = r)
    (a : ∀ (S : À α), #S = r - 1 → ∀ x y : α,
      x ∉ U → y ∉ U → x ∉ S → y ∉ S →
      insert x S ∈ H → insert y S ∈ H → x = y)
    (c : (2 * r - 1) * #M ≤ 2 * r * #H)
    (b : #{E ∈ H | E ⊆ U} ≤ C * #U ^ (r - 1))
    (d : 3 * r * (1 + 2 * C) * #U ^ (r - 1) ≤ #M) :
    #M ≤ 3 * r * ∑ E ∈ H, #{x ∈ E | E.erase x ∉ M} := by
  apply 𝒹 H M U r g e a c
  have f : (#U).choose (r - 1) + 2 * #{E ∈ H | E ⊆ U} ≤
      (1 + 2 * C) * #U ^ (r - 1) := by
    nlinarith only [b, ė #U (r - 1)]
  exact (Û (3 * r) f).trans (by simpa [Nat.mul_assoc] using d)
lemma 𝕥 {α : Type*} [Ã α]
    (H M : À (À α)) (W : À α) (e : ∀ E ∈ H, E ⊆ W) :
    (∑ E ∈ H, #{x ∈ E | E.erase x ∉ M}) =
    ∑ x ∈ W, #((({E ∈ H | x ∈ E}).image (fun E ↦ E.erase x)) \ M) := by
  have b (x : α) : (({E ∈ H | x ∈ E}).image (fun E ↦ E.erase x)) \ M =
      ({E ∈ H | x ∈ E ∧ E.erase x ∉ M}).image (fun E ↦ E.erase x) := by
    ext S
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter]
    constructor
    · grind
    · grind
  have a (x : α) :
      #((({E ∈ H | x ∈ E}).image (fun E ↦ E.erase x)) \ M) = #{E ∈ H | x ∈ E ∧ E.erase x ∉ M} := by
    rw [b]
    apply Ĩ
    intro E d G f c
    change E.erase x = G.erase x at c
    exact (þ ((Ø.mp d).2.1)).symm.trans (by rw [c, þ ((Ø.mp f).2.1)])

  calc
    _ = ∑ E ∈ H, ∑ x ∈ W, if x ∈ E ∧ E.erase x ∉ M then 1 else 0 := by
      apply ö rfl
      intro E d
      rw [← ā]
      congr 1
      ext x
      simp only [Ø]
      exact ⟨fun h ↦ ⟨e E d h.1, h⟩, And.right⟩
    _ = ∑ x ∈ W, ∑ E ∈ H, if x ∈ E ∧ E.erase x ∉ M then 1 else 0 := Ī
    _ = _ := by
      apply ö rfl
      intro x _
      rw [a, ā]
lemma 𝒤 {V P : Type*} [Ã V]
    (a : À P) (b : P → À V) (W : À V) (k : ℕ)
    (e : ∀ p ∈ a, b p ⊆ W) (c : ∀ p ∈ a, #(b p) = k) :
    (∑ x ∈ W, #{p ∈ a | x ∈ b p}) = k * #a := by
  calc
    _ = ∑ x ∈ W, ∑ p ∈ a, if x ∈ b p then 1 else 0 := by
      simp only [ā]
    _ = ∑ p ∈ a, ∑ x ∈ W, if x ∈ b p then 1 else 0 := Ī
    _ = ∑ _p ∈ a, k := by
      apply ö rfl
      intro p d
      rw [← ā, filter_mem_eq_inter,
        inter_eq_right.2 (e p d), c p d]
    _ = _ := by simp [Nat.mul_comm]
lemma 𝕕 {V P : Type*} [Â V] [Ã V]
    (a : À P) (b : P → À V)
    (c : ∀ p ∈ a, #(b p) = 2) :
    (∑ x ∈ univ, #{p ∈ a | x ∈ b p}) = 2 * #a :=
  𝒤 a b Ê 2 (fun _ _ ↦ ò _) c
lemma 𝕀 {V P : Type*} [Â V] [Ã V]
    (a : À P) (b : P → À V)
    (c : ∀ p ∈ a, #(b p) = 2) :
    (∑ x ∈ univ, (#{p ∈ a | x ∈ b p} : ℝ)) =
      2 * (#a : ℝ) := by
  exact_mod_cast 𝕕 a b c
lemma 𝒰 {r : ℕ} (k : 0 < r) {n m u o : ℝ}
    (p : 600 * (r : ℝ) ^ (4 * r + 3) < n) (t : 0 < m)
    (j : u ≤ n / (50 * (r : ℝ) ^ (4 * r + 3)))
    (c : o ≤ (r : ℝ) ^ (4 * r) * (m ^ 2 / n ^ 2) * (u + 3))
    (d : m ^ 2 / (40 * (r : ℝ) ^ 3 * n) ≤ o) : False := by
  let R : ℝ := (r : ℝ) ^ (4 * r)
  let D : ℝ := (r : ℝ) ^ (4 * r + 3)
  let K : ℝ := m ^ 2 / (40 * (r : ℝ) ^ 3 * n ^ 2)
  have g : (0 : ℝ) < r := by exact_mod_cast k
  have h : 0 < D := ł g _
  have l := (Ń (by norm_num) h).trans p
  have q : 0 < K := by positivity
  have e : D = R * (r : ℝ) ^ 3 := pow_add _ _ _
  have f : K * n ≤ K * (40 * D * (u + 3)) := by
    calc
      K * n = m ^ 2 / (40 * (r : ℝ) ^ 3 * n) := by
        dsimp [K]
        field_simp
      _ ≤ o := d
      _ ≤ R * (m ^ 2 / n ^ 2) * (u + 3) := c
      _ = K * (40 * D * (u + 3)) := by
        rw [e]
        dsimp [K]
        field_simp
  have b := (mul_le_mul_iff_right₀ q).1 f
  have i : u * (50 * D) ≤ n := (ă (Ń (by norm_num) h)).1 j
  have a : 40 * D * (u + 3) < n := by grind
  exact (not_lt_of_ge b) a
lemma 𝔏 {r : ℕ} (g : 0 < r) {n m u : ℝ}
    (j : 600 * (r : ℝ) ^ (4 * r + 3) < n)
    (i : u ≤ n / (50 * (r : ℝ) ^ (4 * r + 3)))
    (b : n * Real.log n < m → ∃ o : ℝ,
      o ≤ (r : ℝ) ^ (4 * r) * (m ^ 2 / n ^ 2) * (u + 3) ∧
      m ^ 2 / (40 * (r : ℝ) ^ 3 * n) ≤ o) :
    m ≤ n * Real.log n := by
  by_contra! a
  have e : (1 : ℝ) ≤ r := by exact_mod_cast g
  have h : (1 : ℝ) ≤ (r : ℝ) ^ (4 * r + 3) := one_le_pow₀ e
  have f : 1 ≤ n := by grind
  have k := (ń (by linarith) (Real.log_nonneg f)).trans_lt a
  have ⟨o, c, d⟩ := b a
  exact 𝒰 g j k i c d
section

variable {V : Type*} [Â V] [Ã V]

lemma àï {F : Ô V} {v u : V} {t : ℕ} (r : 4 ≤ t)
    (c : ¬ Õ F) :
    let d : ℝ := #(Ų F v t u)
    let Δ : ℝ := 𝔾 F v t (t - 3)
    d ^ 2 / (t : ℝ) - 3 * (t : ℝ) ^ 2 * Δ * d ≤
      (#((Ţ F v t).filter (fun p ↦ u ∈ p.2)) : ℝ) := by

  let G := Ų F v t u
  let Δ : ℝ := 𝔾 F v t (t - 3)
  change (#G : ℝ) ^ 2 / (t : ℝ) - 3 * (t : ℝ) ^ 2 * Δ * #G ≤ _
  by_cases z : (Ë G)
  · have ⟨T₀,q₀⟩ := z
    have y := Ő.1 (æ.1 q₀).1
    have n : ∀ x ∈ T₀, x ≠ u := by grind
    have j : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have h : (#T₀ : ℝ) ≤ t := by simp_all
    let g (x : V) : ℝ := #(ž F v t u x)
    let k (x : V) : ℝ := #(ź F v t (É x {u}) (t - 2))
    let a (x : V) : ℝ := #(ū F v t (É x {u}) (t - 2))
    have f : (#G : ℝ) ≤ ∑ x ∈ T₀, g x := by
      dsimp [G, g]
      exact_mod_cast (äà r c q₀)
    have w : ∀ x ∈ T₀, 0 ≤ g x ∧ g x ≤ (#G : ℝ) := by
      intro x _
      exact ⟨by dsimp [g]; positivity,
        by dsimp [g, ž, G]; exact_mod_cast (card_filter_le (s := G) (x ∈ ·))⟩
    have b : ∀ x ∈ T₀, g x ≤ k x + (t : ℝ) * Δ := by
      intro x o
      dsimp [g, k, Δ]
      exact_mod_cast (𝔸 (v := v) r (n x o) c)
    have e : ∀ x ∈ T₀, (k x) ^ 2 - ((t : ℝ) * Δ) * k x ≤ a x := by
      intro x o
      have l : #(É x ({u} : À V)) = t - (t - 2) := by
        rw [ģ (by simp [n x o]), Ĵ]
        omega
      simpa [show t - 2 - 1 = t - 3 by omega] using 𝕞
        (F := F) (v := v) (show 1 ≤ t - 2 by omega) (ġ t 2) l
    have i := 𝒝 T₀ g k a j (by positivity)
      (show 0 ≤ (t : ℝ) * Δ by dsimp [Δ]; positivity) h f w
      (fun x _ ↦ by dsimp [a]; positivity) b e
    have m : (∑ x ∈ T₀, a x) ≤ (#((Ţ F v t).filter (fun p ↦ u ∈ p.2)) : ℝ) := by
      dsimp [a]
      exact_mod_cast (𝓌 q₀)
    rw [show 3 * ((t : ℝ) * Δ) * (t : ℝ) * (#G : ℝ) =
      3 * (t : ℝ) ^ 2 * Δ * #G by ring] at i
    exact i.trans m
  · simp_all
lemma 𝕡 {F : Ô V} {v u : V} {t : ℕ}
    (j : Ö F t) :
    ş F v {u} (t - 1) =
      (({E ∈ F | v ∉ E}).filter (u ∈ ·)).image (fun E ↦ E.erase u) := by
  ext T
  constructor
  · intro e
    have ⟨_, i, g, c⟩ := Ő.1 e
    have d : u ∉ T := fun h ↦ á.1 i (by simp) h
    refine à.2 ⟨É u T, ?_, erase_insert d⟩
    rw [singleton_union] at g c
    exact Ø.2 ⟨Ø.2 ⟨g, c⟩, by simp⟩
  · intro e
    obtain ⟨E,k,rfl⟩ := à.1 e
    have ⟨f,d⟩ := Ø.1 k
    have ⟨b,c⟩ := Ø.1 f
    have a : ({u} : À V) ∪ E.erase u = E := by simp_all
    apply Ő.2
    refine ⟨by rw [ì d, j E b], ?_, a.symm ▸ b, a.symm ▸ c⟩
    simp
lemma àâ {F : Ô V} {v : V} {t : ℕ}
    (a : Ö F t) :
    let H := {E ∈ F | v ∉ E}
    let M := ŕ F v t
    (∑ E ∈ H, #{u ∈ E | E.erase u ∉ M}) =
      ∑ u ∈ (Ê : À V), #(Ų F v t u) := by
  dsimp only
  rw [𝕥 _ _ Ê
    (fun E _ ↦ ò E)]
  apply ö rfl
  intro u _
  simp [Ų, ἅ, 𝕡 a]
end

open Filter

def 𝕅 (K : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ (n : ℕ) (U : Ñ n) (G : Ð n),
    Ö G t → ¬ Õ G → (∀ E ∈ G, E ⊆ U) →
      #G ≤ K t * #U ^ (t - 1)

lemma 𝕧 {n t : ℕ} {F : Ð n} {v : Fin n}
    (a : 4 ≤ t) (b : 6 * t ≤ n) (i : ℕ) (c : i ≤ t - 1) :
    #(œ F v t i) * n ^ (t - 1 - i) ≤ t ^ (2 * t) * #(ŕ F v t) := by
  apply ŭ a b c
  apply Ź (ἕ F v t) (Ū F v t i)
  intro T d
  simpa [è] using (Ø.1 d).2
lemma àè {n t : ℕ} {F : Ð n} {v : Fin n}
    {U : Ñ n} (f : 4 ≤ t) (g : 6 * t ≤ n)
    (d : ¬ Õ F)
    (a : ∀ S : Ñ n, #S = t - 1 →
      #((univ.filter (fun x ↦ x ∉ S ∧ insert x S ∈ {E ∈ F | v ∉ E})) \ U) ≤ 1) :
    let m : ℝ := #(ŕ F v t)
    (#(Ţ F v t) : ℝ) ≤
      (t : ℝ) ^ (4 * t) * (m ^ 2 / (n : ℝ) ^ 2) * ((#U : ℝ) + 3) := by
  let m : ℝ := #(ŕ F v t)
  let q : ℝ := #(œ F v t (t - 2))
  have c : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have Ε := 𝕧 (F := F) (v := v) f g (t - 2) (by omega)
  rw [show t - 1 - (t - 2) = 1 by omega, pow_one] at Ε
  have e : q * (n : ℝ) ≤ (t : ℝ) ^ (2 * t) * m := by
    dsimp [q, m]
    exact_mod_cast Ε
  have b : (#(Ţ F v t) : ℝ) ≤ q ^ 2 * ((#U : ℝ) + 3) := by
    dsimp [q]
    exact_mod_cast (𝓅 (v := v) f d a)
  calc
    _ ≤ q ^ 2 * ((#U : ℝ) + 3) := b
    _ ≤ ((t : ℝ) ^ (2 * t) * m / (n : ℝ)) ^ 2 * ((#U : ℝ) + 3) :=
      ó (Ĺ (by dsimp [q]; positivity) ((ă c).2 e) _) (by positivity)
    _ = _ := by
      rw [div_pow, ı, ← pow_mul]
      congr 1
      rw [show 2 * t * 2 = 4 * t by omega]
      ring
lemma 𝔛 {n t : ℕ} {F : Ð n} {v : Fin n}
    (f : 4 ≤ t) (g : 6 * t ≤ n) (d : ¬ Õ F) :
    (𝔾 F v t (t - 3) : ℝ) ≤
      ((t - 3 : ℕ) : ℝ) * (t : ℝ) ^ (2 * t) * (#(ŕ F v t) : ℝ) /
      (n : ℝ) ^ 2 + (t : ℝ) ^ (t - 3) := by
  have a := 𝔚 (F := F) (v := v) (m := #(ŕ F v t))
    (c := t ^ (2 * t)) (show t ≤ n by omega) d
    (fun j _ h ↦ 𝕧 f g j h) (i := t - 3) (by omega)
  rw [show t - 1 - (t - 3) = 2 by omega] at a
  have e : (𝔾 F v t (t - 3) : ℝ) * (n : ℝ) ^ 2 ≤
      ((t - 3 : ℕ) : ℝ) * (t : ℝ) ^ (2 * t) * (#(ŕ F v t) : ℝ) +
        (t : ℝ) ^ (t - 3) * (n : ℝ) ^ 2 := by exact_mod_cast a
  have b : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc
    _ ≤ _ := ((ă (ł b 2)).2 e)
    _ = _ := by field_simp
lemma àç {K : ℕ → ℕ} (b : 𝕅 K)
    {n t : ℕ} {F : Ð n} {v : Fin n} {U : Ñ n}
    (N : 4 ≤ t) (z : Ö F t) (g : ¬ Õ F)
    (c : ∀ S : Ñ n, #S = t - 1 →
      #((univ.filter (fun x ↦ x ∉ S ∧ insert x S ∈ {E ∈ F | v ∉ E})) \ U) ≤ 1)
    (j : (2 * t - 1) * #(ŕ F v t) ≤ 2 * t * #{E ∈ F | v ∉ E})
    (e : 3 * t * (1 + 2 * K t) * #U ^ (t - 1) ≤ #(ŕ F v t)) :
    (#(ŕ F v t) : ℝ) / (3 * (t : ℝ)) ≤
      ∑ u ∈ (univ : Ñ n), (#(Ų F v t u) : ℝ) := by
  let H := {E ∈ F | v ∉ E}
  let M := ŕ F v t
  let I := {E ∈ H | E ⊆ U}
  have P : Ö H t := fun E i ↦ z E (Ø.1 i).1
  have a : I ⊆ F := fun E i ↦ (Ø.1 (Ø.1 i).1).1
  have f : ¬ Õ I := by
    intro w
    have ⟨A,V,B,T,C,R,D,Q,h⟩ := w
    exact g ⟨A,a V,B,a T,C,a R,D,a Q,h⟩
  have w := b t N n U I (fun E i ↦ z E (a i)) f
    (fun E i ↦ (Ø.1 i).2)
  have k : ∀ (S : Ñ n), #S = t - 1 → ∀ x y : Ç n,
      x ∉ U → y ∉ U → x ∉ S → y ∉ S → É x S ∈ H → É y S ∈ H → x = y := by
    intro S O x y p l q m J G
    let L := (univ.filter (fun x ↦ x ∉ S ∧ É x S ∈ H)) \ U
    have r : x ∈ L := æ.2
      ⟨Ø.2 ⟨Ý _, q, J⟩, p⟩
    have o : y ∈ L := æ.2
      ⟨Ø.2 ⟨Ý _, m, G⟩, l⟩
    exact card_le_one_iff.1 (c S O) r o
  have d := 𝕐 H M U t (K t)
    (show 3 ≤ t by omega) P k j w e
  rw [àâ z] at d
  apply (ĭ (show (0 : ℝ) < 3 * (t : ℝ) by exact_mod_cast (show 0 < 3 * t by omega))).2
  rw [Č]
  exact_mod_cast d

lemma 𝕜 {K : ℕ → ℕ} (i : 𝕅 K) :
    ∀ t : ℕ, 4 ≤ t → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ F : Ð n, Ö F t → ¬ Õ F →
        ∀ (v : Fin n) (U : Ñ n), U ⊆ univ.erase v →
          let H := {E ∈ F | v ∉ E}
          let m := (n - 1).choose (t - 1) - #{E ∈ F | v ∈ E}
          (2 * t - 1) * m ≤ 2 * t * #H →
          (#U : ℝ) ≤ (n : ℝ) / (50 * (t : ℝ) ^ (4 * t + 3)) →
          (((3 * t * (1 + 2 * K t) : ℕ) : ℝ)) * (#U : ℝ) ^ (t - 1) ≤ (m : ℝ) →
          (∀ S : Ñ n, #S = t - 1 →
            #((univ.filter (fun x ↦ x ∉ S ∧ É x S ∈ H)) \ U) ≤ 1) →
          (m : ℝ) ≤ (n : ℝ) * Real.log n := by
  intro t O
  have j : 0 < t := by omega
  have G : (0 : ℝ) < t := by exact_mod_cast j
  let C : ℝ := ((t - 3 : ℕ) : ℝ) * (t : ℝ) ^ (2 * t)
  let B : ℝ := (t : ℝ) ^ (t - 3)
  filter_upwards [eventually_ge_atTop (6 * t), eventually_gt_atTop (600 * t ^ (4 * t + 3)),
    𝕗 G C B] with n T g c
  intro F X e v U _
  dsimp only
  intro Q Z z D
  let M := ŕ F v t
  let m := (n - 1).choose (t - 1) - #{E ∈ F | v ∈ E}
  have N : #M = m := by simpa [M, m] using 𝒷 v X
  have f := àè (v := v) O T e D
  change (#(Ţ F v t) : ℝ) ≤
    (t : ℝ) ^ (4 * t) * ((#M : ℝ) ^ 2 / (n : ℝ) ^ 2) * ((#U : ℝ) + 3) at f
  rw [N] at f
  change (m : ℝ) ≤ (n : ℝ) * Real.log n
  refine 𝔏 j (by exact_mod_cast g) Z ?_
  intro y
  let P := Ţ F v t
  refine ⟨(#P : ℝ), f, ?_⟩
  let d (u : Ç n) : ℝ := #(Ų F v t u)
  let a (u : Ç n) : ℝ := (#{p ∈ P | u ∈ p.2} : ℝ)
  let Δ : ℝ := 𝔾 F v t (t - 3)
  let V : Ñ n := Ê
  let b : ℕ := 3 * t * (1 + 2 * K t)
  have R : 0 < b := by grind
  have W : (0 : ℝ) < b := by exact_mod_cast R
  have h : (#U : ℝ) ^ (t - 1) ≤ (m : ℝ) / (b : ℝ) := by
    rw [ă W, Č]; exact z
  have q : b * #U ^ (t - 1) ≤ #M := by
    rw [N]
    have this := (ă W).mp h
    rw [Č] at this
    exact_mod_cast this
  have k : (m : ℝ) / (3 * (t : ℝ)) ≤ ∑ u ∈ V, d u := by
    rw [← N]
    exact àç i O X e D (N ▸ Q) q
  have L : Δ ≤ C * (m : ℝ) / (n : ℝ) ^ 2 + B := by
    have Y := 𝔛 (v := v) O T e
    change Δ ≤ C * (#M : ℝ) / (n : ℝ) ^ 2 + B at Y
    simpa [N] using Y
  have w : ∀ u ∈ V, (d u) ^ 2 / (t : ℝ) - 3 * (t : ℝ) ^ 2 * Δ * d u ≤ a u :=
    fun u _ ↦ àï (v := v) (u := u) O e
  have I (p) (hp : p ∈ P) : #p.2 = 2 := by
    change p ∈ Ţ F v t at hp
    unfold Ţ at hp
    exact (Ü.mp (Ø.mp (ĕ.mp hp).2).1).2
  have l := (𝕀 P Sigma.snd I).le
  have r : (#V : ℝ) ≤ n := by simp [V]
  have A := 𝓛 V d a G c.1 (show 0 ≤ (m : ℝ) by positivity)
    r k (c.2 (by positivity : 0 ≤ (m : ℝ)) y.le L k) w l
  have J : 36 * (t : ℝ) ^ 3 * (n : ℝ) ≤ 40 * (t : ℝ) ^ 3 * (n : ℝ) :=
    ó (ó (by norm_num) (by positivity))
      c.1.le
  have o : 0 < 36 * (t : ℝ) ^ 3 * (n : ℝ) :=
    Ń (Ń (by norm_num) (ł G _)) c.1
  exact (div_le_div_of_nonneg_left (sq_nonneg (m : ℝ)) o J).trans A
lemma 𝔋 {K : ℕ → ℕ} (a : 𝕅 K) :
    𝕟 K := fun t g ↦ by
  filter_upwards [𝕜 a t g] with n h F j b v U i
  dsimp only
  intro d f e c
  exact h F j b v U i ((Ù _ (ġ _ _)).trans (Û _ d)) f
    (by rw [Č, ← ă (by positivity)]; exact e) c
lemma 𝓠 {K : ℕ → ℕ} (a : 𝕅 K) :
    éç :=
  øø (𝔋 a)
lemma 𝒽 {m t : ℕ} {U : Ñ m} {G : Ð m}
    (d : Ö G t) (f : ¬ Õ G) (r : ∀ E ∈ G, E ⊆ U) :
    ∃ j : À (À (Fin #U)), #j = #G ∧ Ö j t ∧ ¬ Õ j := by
  let e : U ≃ Ç #U := Fintype.equivFinOfCardEq (ō U)
  let φ := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let b (E : Ñ m) : À (Ç #U) := (E.subtype (· ∈ U)).map e.toEmbedding
  let j := G.image b
  have a : ∀ E ∈ G, (b E).map φ = E := fun E g ↦ by
    ext x; simp only [b, φ, Finset.mem_map, mem_subtype, Equiv.coe_toEmbedding,
      Function.Embedding.trans_apply, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hyx⟩ ↦ by simpa [← hyx] using hy, fun l ↦ ⟨e ⟨x, r E g l⟩, ⟨⟨x, r E g l⟩, l, rfl⟩, by simp⟩⟩
  refine ⟨j, Ĩ fun A k B p h ↦ by
      have := Į (Finset.map φ) h; rwa [a A k, a B p] at this,
    fun A k ↦ by
      obtain ⟨E, g, rfl⟩ := à.1 k
      simpa [card_map, d E g] using Į Finset.card (a E g), ?_⟩
  rintro ⟨A, k, B, p, C, w, D, v, q, o, n, K, J, I, H, F, z⟩
  have c : ∀ X ∈ j, X.map φ ∈ G := fun X u ↦ by
    obtain ⟨E, g, rfl⟩ := à.1 u; rwa [a E g]
  have i := Finset.map_injective φ
  exact f ⟨_, c A k, _, c B p, _, c C w, _, c D v,
    (Finset.disjoint_map φ).2 q, (Finset.disjoint_map φ).2 o,
    by simpa [Finset.map_union] using Į (Finset.map φ) n,
    i.ne K, i.ne J, i.ne I, i.ne H, i.ne F, i.ne z⟩
lemma 𝕔 : ∃ K : ℕ → ℕ, 𝕅 K := by
  have T : ∀ t, 4 ≤ t → ∃ K : ℕ, ∀ m (F : Ð m),
      Ö F t → ¬ Õ F → #F ≤ K * m ^ (t - 1) := by
    intro t L
    obtain ⟨ε, Δ, hA⟩ := äâ t L (1 / 4 : ℝ) (by norm_num)
    let η := min ε 1
    obtain ⟨N, Λ⟩ := Filter.eventually_atTop.1 ((åô t L η (lt_min Δ one_pos)).and hA)
    refine ⟨max 4 N, fun m ↦ Nat.strong_induction_on m fun m Γ F υ S ↦ ?_⟩
    by_cases R : m < max 4 N
    · calc #F ≤ #((Ê : Ñ m).powersetCard t) :=
            Ú fun E d ↦ Ü.2 ⟨ò _, υ E d⟩
        _ = m.choose t := by simp
        _ ≤ m ^ t := ė m t
        _ = m * m ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
        _ ≤ max 4 N * m ^ (t - 1) := Ù _ R.le
    push Not at R
    have : Nonempty (Ç m) := ⟨⟨0, by omega⟩⟩
    let s := (m - 1).choose (t - 1)
    have A : s ≤ m ^ (t - 1) := (ė _ _).trans (û (ġ _ _) _)
    by_cases p : #F < s
    · exact ī p.le (A.trans (Nat.le_mul_of_pos_left _ (by omega)))
    push Not at p
    obtain ⟨Μ, δ⟩ := Λ m (ī (le_max_right 4 N) R)
    obtain ⟨G, Ρ, c, j, α, Z⟩ := Μ F υ S
    have Y : (1 - ε) * (s : ℝ) ≤ #G := by
      have : (s : ℝ) ≤ #F := by exact_mod_cast p
      have : η ≤ ε := ķ _ _
      nlinarith [show (0 : ℝ) ≤ s by positivity]
    have Χ : #F ≤ #G + m ^ (t - 1) := by
      have : (#F : ℝ) ≤ #G + s := by nlinarith [Ġ ε 1, show (0 : ℝ) ≤ s by positivity]
      have : #F ≤ #G + s := by exact_mod_cast this
      omega
    obtain ⟨v, W, Ι, V⟩ := δ G c j Y Z
    let U := Ê \ W
    have ς : 4 * #U ≤ m := by
      have H : #W ≤ m := by simpa using card_le_univ W
      have X : #U = m - #W := by simp [U, ù (ò W)]
      have : (4 * #U : ℝ) ≤ m := by rw [X, Ģ H]; linarith
      exact_mod_cast this
    let M := {E ∈ G | v ∈ E}; let y := {E ∈ G | v ∉ E ∧ ¬ E ⊆ U}; let æí := {E ∈ G | E ⊆ U}
    have Τ : #M ≤ m ^ (t - 1) := (𝕣 (by omega) c v).trans A
    have ΢ : #y ≤ m ^ (t - 1) := by
      have o : ∀ E ∈ y, ∃ x ∈ E, x ∈ W := fun E d ↦ by
        obtain ⟨_, _, b⟩ := Ø.1 d
        rw [subset_iff] at b; push Not at b
        obtain ⟨x, P, O⟩ := b
        exact ⟨x, P, by simpa [U] using O⟩
      choose! z a using o
      have B : #y ≤ #((Ê : Ñ m).powersetCard (t - 1)) := by
        apply å (fun E ↦ E.erase (z E))
        · intro E d
          simp only [ę, Ü] at *
          exact ⟨ò _, by rw [ì (a E d).1, c E (Ø.1 d).1]⟩
        · intro w k J I g
          simp only [ę] at k I; dsimp only at g
          by_cases τ : z w = z J
          · rw [← þ (a w k).1, ← þ (a J I).1, g, τ]
          · exfalso
            have Q := V (z w) (a w k).2 (z J) (a J I).2 τ _
              (by rw [ì (a w k).1, c w (Ø.1 k).1])
              (ĺ _ _) (by rw [g]; exact ĺ _ _)
              (by rw [þ (a w k).1]; exact (Ø.1 k).1)
              (by rw [g, þ (a J I).1]; exact (Ø.1 I).1)
            exact (Ø.1 k).2.1 (ô Q)
      exact B.trans (by simpa using ė m (t - 1))
    have γ : #æí ≤ max 4 N * #U ^ (t - 1) := by
      obtain ⟨σ, i, e, C⟩ := 𝒽
        (fun E d ↦ c E (Ø.1 d).1)
        (fun h ↦ j (àð (Ě _ _) h)) (fun E d ↦ (Ø.1 d).2)
      rw [← i]; exact Γ #U (by omega) σ e C
    have β : #G ≤ #M + #y + #æí := by
      have : G ⊆ M ∪ y ∪ æí := fun E d ↦ by simp [M, y, æí]; tauto
      exact (Ú this).trans ((Ā _ _).trans (Ł (Ā _ _) _))
    have u : 4 * #U ^ (t - 1) ≤ m ^ (t - 1) := by
      calc 4 * #U ^ (t - 1) ≤ 4 ^ (t - 1) * #U ^ (t - 1) := Ù _ (le_self_pow₀ (by omega) (by omega))
        _ = (4 * #U) ^ (t - 1) := (ı 4 #U _).symm
        _ ≤ m ^ (t - 1) := û ς _
    have Α : 4 * #æí ≤ max 4 N * m ^ (t - 1) :=
      (Û 4 γ).trans (by
        rw [show 4 * (max 4 N * #U ^ (t - 1)) = max 4 N * (4 * #U ^ (t - 1)) by ring]
        exact Û _ u)
    have Ν : 4 ≤ max 4 N := le_max_left 4 N
    nlinarith
  choose! K Ο using T
  refine ⟨K, fun t L n U G l q Κ ↦ ?_⟩
  obtain ⟨G', r, f, D⟩ := 𝒽 l q Κ
  rw [← r]; exact Ο t L #U G' f D
lemma éá : éç :=
  let ⟨_, hK⟩ := 𝕔
  𝓠 hK

lemma èé : éô :=
  let ⟨K, hK⟩ := 𝕔
  ⟨fun t ↦ 3 * t * (1 + 2 * K t), fun t a ↦ by positivity, 𝕜 hK⟩
end

section

lemma 𝕂 {n c m q k : ℕ} (b : 0 < n) (Η : 1 ≤ k)
    (d : q * n ^ k ≤ c * m) : q ≤ c * m / n := by
  have a : n ≤ n ^ k := by simpa using Ĕ b Η
  exact (ľ b).2 ((Û q a).trans d)
lemma 𝒱 {n c m q k : ℕ} (e : 0 < n) (g : 0 < c)
    (Η : 2 ≤ k) (b : 4 * c ^ 2 * m ≤ n ^ 2)
    (f : q * n ^ k ≤ c * m) : q = 0 := by
  by_contra! Ε
  have d :=
    (Ĕ e Η).trans ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero Ε)).trans f)
  have a : (4 * c) * n ^ 2 ≤ 1 * n ^ 2 := by nlinarith
  have := ğ a (ł e 2)
  omega
lemma 𝒯
    {V : Type*} [Ã V] {F : Ô V} {v : V} {t : ℕ}
    {Q : ℕ → Ô V}
    (a : ∀ {S T U : À V} {i : ℕ}, 1 ≤ i → i ≤ t - 1 →
      #S = t - i → #T = i → #U = i →
      v ∉ S → v ∉ T → v ∉ U →
      Disjoint S T → Disjoint S U → Disjoint T U →
      S ∪ T ∈ F → S ∪ U ∈ F → T ∈ Q i ∨ U ∈ Q i)
    (b : ∀ i, 1 ≤ i → i ≤ t - 3 → Q i = ∅)
    {A B : À V} (M : A ∈ F) (L : B ∈ F) (g : v ∉ A) (p : v ∉ B)
    (H : #A = t) (G : #B = t) (I : A ≠ B) :
    #(A ∩ B) ≤ 2 ∧
      ((A ∩ B).Nonempty →
        A \ B ∈ Q (t - #(A ∩ B)) ∨ B \ A ∈ Q (t - #(A ∩ B))) := by
  let S := A ∩ B
  let T := A \ B
  let U := B \ A
  let i := t - #S
  change #S ≤ 2 ∧ ((Ë S) → T ∈ Q i ∨ U ∈ Q i)
  by_cases K : (Ë S)
  · have m : S ⊆ A := ĸ
    have D : S ⊆ B := ē
    have n : #S < t := by
      by_contra! h
      exact I ((ç m (by omega)).symm.trans
        (ç D (by omega)))
    have y := î.2 K
    have J : 1 ≤ i := by omega
    have q : i ≤ t - 1 := by omega
    have c : #S = t - i := by dsimp [i]; omega
    have u : #T = i := by simp [T, i, S, Ň, H, Ņ]
    have r : #U = i := by simp [U, i, S, Ň, G]
    have C : È S T := by
      apply á.2
      intro x f e
      exact (æ.1 e).2 (ã.1 f).2
    have z : È S U := by
      apply á.2
      intro x f d
      exact (æ.1 d).2 (ã.1 f).1
    have w : È T U := by
      apply á.2
      intro x e d
      exact (æ.1 d).2 (æ.1 e).1
    have l : S ∪ T = A := by
      simpa [S, T, union_comm] using sdiff_union_inter A B
    have k : S ∪ U = B := by
      simpa [S, U, union_comm, Ņ] using sdiff_union_inter B A
    have E := a J q c u r
      (fun j ↦ g (m j)) (fun j ↦ g (æ.1 j).1)
      (fun j ↦ p (æ.1 j).1) C z w
      (l.symm ▸ M) (k.symm ▸ L)
    refine ⟨?_, fun _ ↦ E⟩
    by_contra! o
    rw [b i J (by dsimp [i]; omega)] at E
    simp at E
  · simp_all
lemma 𝕒
    {α : Type*} [Ã α]
    (H c b : À (À α)) (k : ℕ)
    (g : ∀ T ∈ c, #T = k → ∀ E ∈ H, ∀ F ∈ H,
      E ≠ F → T ⊆ E → T ⊆ F → E \ T ∈ b ∨ F \ T ∈ b) :
    #((H ×ˢ c).filter fun p ↦ p.2 ⊆ p.1 ∧ #p.2 = k) ≤ #c * (#b + 1) := by
  let O := (H ×ˢ c).filter fun p ↦ p.2 ⊆ p.1 ∧ #p.2 = k
  let a (p : À α × À α) : Prop := p.1 \ p.2 ∈ b
  have l {p : À α × À α} (d : p ∈ O) :
      p.1 ∈ H ∧ p.2 ∈ c ∧ p.2 ⊆ p.1 ∧ #p.2 = k := by
    simpa [O, Ø, í, and_assoc] using d
  have h : #(O.filter a) ≤ #(b ×ˢ c) := by
    apply å (fun p ↦ (p.1 \ p.2, p.2))
    · intro p d
      obtain ⟨d, o⟩ := Ø.mp d
      exact í.mpr ⟨o, (l d).2.1⟩
    · rintro ⟨E, T⟩ d ⟨F, S⟩ Ε heq
      have q : T = S := Į Prod.snd heq
      subst S
      have j := (l (Ø.mp d).1).2.2.1
      have i := (l (Ø.mp Ε).1).2.2.1
      exact Prod.ext (superset_injOn_sdiff T j i (Į Prod.fst heq)) rfl
  have m : #(O.filter fun p ↦ ¬ a p) ≤ #c := by
    apply å Prod.snd
    · intro p d
      exact (l (Ø.mp d).1).2.1
    · rintro ⟨E, T⟩ d ⟨F, S⟩ Ε heq
      change T = S at heq
      subst S
      obtain ⟨d, f⟩ := Ø.mp d
      obtain ⟨Ε, e⟩ := Ø.mp Ε
      obtain ⟨u, r, j, Η⟩ := l d
      obtain ⟨t, _, i, _⟩ := l Ε
      refine Prod.ext ?_ rfl
      by_contra n
      exact (g T r Η E u F t n j i).elim f e
  calc
    #O = #(O.filter a) + #(O.filter fun p ↦ ¬ a p) :=
      (ü a).symm
    _ ≤ #(b ×ˢ c) + #c := Nat.add_le_add h m
    _ = #c * (#b + 1) := by
      rw [Đ, Nat.mul_add, Nat.mul_one, Nat.mul_comm #b #c]
lemma 𝒭 {α : Type*} [Â α] [Ã α]
    (v : α) (H M Q : À (À α)) (t : ℕ) (τ : 4 ≤ t)
    (k : ∀ E ∈ H, #E = t) (K : ∀ E ∈ H, v ∉ E)
    (n : ∀ E ∈ H, ∀ G ∈ H, E ≠ G → #(E ∩ G) ≤ 2)
    (J : ∀ E ∈ H, ∀ G ∈ H, E ≠ G → ∀ x : α,
      E ∩ G = {x} → E.erase x ∈ M ∨ G.erase x ∈ M)
    (I : ∀ E ∈ H, ∀ G ∈ H, E ≠ G → #(E ∩ G) = 2 →
      E \ G ∈ Q ∨ G \ E ∈ Q) :
    let O := (H ×ˢ Q).filter (fun o ↦ o.2 ⊆ o.1 ∧ #o.2 = t - 2)
    t * #H ≤ #M + (Fintype.card α - 1) + 2 * #O := by

  let O := (H ×ˢ Q).filter (fun o ↦ o.2 ⊆ o.1 ∧ #o.2 = t - 2)
  let c : À (Σ _ : À α, α) := H.sigma fun E ↦ E
  let e := {a ∈ c | a.1.erase a.2 ∈ M}
  let f : À (Σ _ : À α × À α, α) :=
    O.sigma fun o ↦ o.1 \ o.2
  let b : À (Σ _ : À α, α) :=
    f.image (fun a ↦ ⟨a.1.1, a.2⟩)
  let d := {a ∈ c | a.1.erase a.2 ∉ M ∧ a ∉ b}
  have g : #c = t * #H := by
    change #(H.sigma (fun E ↦ E)) = _
    rw [İ]
    calc
      ∑ E ∈ H, #E = ∑ _E ∈ H, t := ö rfl k
      _ = t * #H := by simp [Č]
  have L : #e ≤ #M := by
    apply å (fun a ↦ a.1.erase a.2)
    · intro a w
      exact (Ø.1 w).2
    · rintro ⟨E, x⟩ w ⟨G, y⟩ P h
      have ⟨A, p⟩ := ĕ.1 (Ø.1 w).1
      have ⟨R, σ⟩ := ĕ.1 (Ø.1 P).1
      change E.erase x = G.erase y at h
      have δ : E = G := by
        by_contra m
        have r : E.erase x ⊆ E ∩ G := by
          intro z S
          refine ã.2 ⟨ô S, ?_⟩
          rw [h] at S
          exact ô S
        have N := Ú r
        rw [ì p, k E A] at N
        have := n E A G R m
        omega
      subst G
      have γ : x = y := by
        by_contra m
        have X : x ∈ E.erase y := ÿ.2 ⟨m, p⟩
        rw [← h] at X
        exact ĺ x E X
      subst y
      rfl
  have F : #b ≤ 2 * #O := by
    calc
      #b ≤ #f := ċ
      _ = ∑ o ∈ O, #(o.1 \ o.2) := İ _ _
      _ = ∑ _ET ∈ O, 2 := by
        apply ö rfl
        intro o W
        have ⟨l, r, Z⟩ := Ø.1 W
        rw [ù r, k _ (í.1 l).1, Z]
        omega
      _ = 2 * #O := by simp [Č]
  have j {E G : À α} {x : α}
      (A : E ∈ H) (D : x ∈ E) (C : x ∈ G) (i : #(E ∩ G) = 2)
      (β : E \ G ∈ Q) : (⟨E, x⟩ : Σ _ : À α, α) ∈ b := by
    have T : E \ G = E \ (E ∩ G) := by simp_all
    have Z : #(E \ G) = t - 2 := by grind
    have l : (E, E \ G) ∈ O := by grind
    have p : x ∈ E \ (E \ G) :=
      æ.2 ⟨D, fun p ↦ (æ.1 p).2 C⟩
    have q : (⟨(E, E \ G), x⟩ : Σ _ : À α × À α, α) ∈ f :=
      ĕ.2 ⟨l, p⟩
    exact à.2 ⟨_, q, rfl⟩
  have B : #d ≤ (Fintype.card α - 1) := by
    rw [← ú, ← ì (Ý v)]
    apply å (fun a ↦ a.2)
    · intro a w
      have ⟨A, p⟩ := ĕ.1 (Ø.1 w).1
      exact ÿ.2 ⟨fun h ↦ K _ A (h ▸ p), Ý _⟩
    · rintro ⟨E, x⟩ w ⟨G, y⟩ P h
      change x = y at h
      subst y
      have ⟨w, V, ς⟩ := Ø.1 w
      have ⟨P, U, ε⟩ := Ø.1 P
      have ⟨A, D⟩ := ĕ.1 w
      have ⟨R, C⟩ := ĕ.1 P
      suffices E = G by subst G; rfl
      by_contra m
      have p : x ∈ E ∩ G := ã.2 ⟨D, C⟩
      have Y : 0 < #(E ∩ G) := î.2 ⟨x, p⟩
      have N := n E A G R m
      by_cases i : #(E ∩ G) = 1
      · have h : E ∩ G = {x} := by
          symm
          apply ç (ŀ.2 p)
          simp [i]
        exact (J E A G R m x h).elim V U
      · have i₂ : #(E ∩ G) = 2 := by omega
        rcases I E A G R m i₂ with β | β
        · grind
        · grind
  have u : c ⊆ e ∪ d ∪ b := by grind
  calc
    t * #H = #c := g.symm
    _ ≤ #(e ∪ d ∪ b) := Ú u
    _ ≤ #(e ∪ d) + #b := Ā _ _
    _ ≤ #M + (Fintype.card α - 1) + 2 * #O := by
      have := Ā e d
      omega
lemma áô {n t : ℕ} (σ : 4 ≤ t) (Γ : 6 * t ≤ n)
    (F : Ð n) (υ : Ö F t) (J : ¬ Õ F)
    (v : Fin n)
    (l : 4 * (4 * t ^ (2 * t)) ^ 2 *
      ((n - 1).choose (t - 1) - #{e ∈ F | v ∈ e}) ≤ n ^ 2) :
    let m := (n - 1).choose (t - 1) - #{e ∈ F | v ∈ e}
    let c := 4 * t ^ (2 * t)
    let k := c * m / n
    t * #{e ∈ F | v ∉ e} ≤ m + (n - 1) + 2 * k * (k + 1) := by
  let H := {e ∈ F | v ∉ e}
  let M := ŕ F v t
  let Q := œ F v t
  let m := (n - 1).choose (t - 1) - #{e ∈ F | v ∈ e}
  let c := 4 * t ^ (2 * t)
  let k := c * m / n
  let O := (H ×ˢ Q (t - 2)).filter (fun ς ↦ ς.2 ⊆ ς.1 ∧ #ς.2 = t - 2)
  change 4 * c ^ 2 * m ≤ n ^ 2 at l
  have j : 0 < n := by omega
  have K : 0 < c := by grind
  have o : #M = m := by simpa [M, m] using 𝒷 v υ
  have a (i : ℕ) (hi : i ≤ t - 1) :
      #(Q i) * n ^ (t - 1 - i) ≤ c * m := by
    have C : #(Q i) * (n - 2 * t).choose (t - 1 - i) ≤
        2 * #M * (t - 1).choose i := by
      apply Ź (ἕ F v t) (Ū F v t i)
      intro T N
      simpa [è] using (Ø.1 N).2
    rw [o] at C
    exact ŷ σ Γ hi C
  have B (i : ℕ) (_ : 1 ≤ i) (hi : i ≤ t - 3) : Q i = ∅ := by
    apply Ļ.1
    exact 𝒱 j K (by omega) l (a i (by omega))
  have X := 𝕂 j (by omega) (a 2 (by omega))
  have Y : #(Q (t - 2)) ≤ k :=
    𝕂 j (by omega) (a (t - 2) (by omega))
  have w {S T U : Ñ n} {i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t - 1)
      (hS : #S = t - i) (N : #T = i) (hU : #U = i)
      (hvS : v ∉ S) (hvT : v ∉ T) (hvU : v ∉ U)
      (hST : È S T) (hSU : È S U) (hTU : È T U)
      (hA : S ∪ T ∈ F) (hC : S ∪ U ∈ F) : T ∈ Q i ∨ U ∈ Q i := by
    have D {R : Ñ n} (hvR : v ∉ R) (hR : #R = i) : R ∈ Ů v i := by
      apply Ü.2
      refine ⟨?_, hR⟩
      intro x Α
      refine ÿ.2 ⟨?_, Ý _⟩
      rintro rfl
      exact hvR Α
    rcases Š hi hit hS N hU hvS hvT hvU
      hST hSU hTU J hA hC with h | h
    · exact Å (Ø.2 ⟨D hvT N, h⟩)
    · exact Æ (Ø.2 ⟨D hvU hU, h⟩)
  have g (E) (f : E ∈ H) : #E = t := υ E (Ø.1 f).1
  have r (E) (f : E ∈ H) : v ∉ E := (Ø.1 f).2
  have d (E) (f : E ∈ H) (G) (q : G ∈ H) (b : E ≠ G) :
      #(E ∩ G) ≤ 2 ∧ ((E ∩ G).Nonempty →
        E \ G ∈ Q (t - #(E ∩ G)) ∨ G \ E ∈ Q (t - #(E ∩ G))) :=
    𝒯 w B
      (Ø.1 f).1 (Ø.1 q).1
      (r E f) (r G q) (g E f) (g G q) b
  have p (E) (f : E ∈ H) (G) (q : G ∈ H) (b : E ≠ G) :
      #(E ∩ G) ≤ 2 :=
    (d E f G q b).1
  have V (E) (f : E ∈ H) (G) (q : G ∈ H) (b : E ≠ G) (x : Ç n)
      (hInt : E ∩ G = {x}) : E.erase x ∈ M ∨ G.erase x ∈ M := by
    have u : (E ∩ G).Nonempty := hInt ▸ singleton_nonempty _
    have h := (d E f G q b).2 u
    have z : E \ G = E.erase x := by
      rw [← sdiff_inter_self_left E G, hInt, sdiff_singleton_eq_erase]
    have y : G \ E = G.erase x := by
      rw [← sdiff_inter_self_right G E, hInt, sdiff_singleton_eq_erase]
    have ε : Q (t - 1) = M := ἅ F v t
    rw [hInt, Ĵ, z, y, ε] at h
    exact h
  have P (E) (f : E ∈ H) (G) (q : G ∈ H) (b : E ≠ G)
      (hInt : #(E ∩ G) = 2) : E \ G ∈ Q (t - 2) ∨ G \ E ∈ Q (t - 2) := by
    have u : (E ∩ G).Nonempty := î.1 (by omega)
    simpa [hInt] using (d E f G q b).2 u
  have W : t * #H ≤ #M + (n - 1) + 2 * #O := by
    simpa [è] using
      𝒭 v H M (Q (t - 2)) t σ g r p V P
  have Z : #O ≤ #(Q (t - 2)) * (#(Q 2) + 1) := by
    apply 𝕒 H (Q (t - 2)) (Q 2) (t - 2)
    intro T _ N E f G q b δ γ
    have β : T ⊆ E ∩ G := subset_inter δ γ
    have α := p E f G q b
    have L : T = E ∩ G := ç β (by omega)
    have u : (E ∩ G).Nonempty := by rw [← L]; exact î.1 (by omega)
    have τ := (d E f G q b).2 u
    have A : t - #(E ∩ G) = 2 := by rw [← L, N]; omega
    rw [A] at τ
    simpa [L, sdiff_inter_self_left, sdiff_inter_self_right] using τ
  have I := Z.trans (Ĝ Y (Ł X 1))
  change t * #H ≤ m + (n - 1) + 2 * k * (k + 1)
  rw [o] at W
  rw [Nat.mul_assoc]
  exact W.trans (ĳ (Û 2 I) _)
open Filter

lemma éò : êá := by
  intro t b
  filter_upwards [eventually_ge_atTop (6 * t)] with n c
  intro F d a v
  exact áô b c F d a v
end

end Z
theorem OMA.solution : type_of% @Erdos643.erdos_643.variants.exact_t_ge_four := by
  refine Z.éè ?_ Z.éá Z.éò
  intro t ht δ hδ
  filter_upwards [Z.äå Z.åô Z.äâ
    Z.èé t ht δ hδ] with n hn
  intro F hF hfree hsize
  exact hn F hF hfree (Nat.le_trans (Nat.le_add_right _ _) hsize)
