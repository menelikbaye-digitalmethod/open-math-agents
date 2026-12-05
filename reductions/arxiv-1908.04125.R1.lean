import OMAStatements.S_arxiv_1908_04125
import Mathlib

-- Reduction arxiv-1908.04125.R1 of the minimal logarithmic signature (MLS) conjecture:
-- every finite group G has a logarithmic signature of length sum of b_j p_j, where
-- |G| = prod of p_j ^ b_j.
--
-- Proved here (the standard reduction to simple groups; the solvable case is Proposition
-- 3.1 of Gonzalez Vasco, Roetteler and Steinwandt, On minimal length factorizations of
-- finite groups, Exp. Math. 12 (2003), cited as [4] in arXiv:1908.04125):
-- * extension lemma: if N is a normal subgroup of G and both N and G/N have an MLS, then
--   so does G (lift the blocks of G/N through a section of the quotient map and append the
--   blocks of N; lengths add because |G| = |N| |G/N| and the weight is additive);
-- * groups of prime order have an MLS (one block, the whole group);
-- * strong induction on |G|: the trivial group has the empty signature; a nontrivial
--   non-simple group has a proper nontrivial normal subgroup (extension lemma); a simple
--   group of prime order is done; a simple group of non-prime order with an exact
--   factorization G = AB into proper subgroups (A meet B trivial, |A||B| = |G|) is handled
--   by H1, since A and B are smaller; the remaining simple groups are H2.
--
-- H1: exact factorization lemma: if A meet B is trivial and |A||B| = |G|, then MLSs of A
--     and B give an MLS of G (the blocks of A followed by those of B). Proved separately.
--     It applies for example to A_n with n odd (A_(n-1) times the cyclic group of an
--     n-cycle) and to PSL(2,7) (S_4 times C_7).
-- H2: every finite simple group of non-prime order (i.e. nonabelian) that has no exact
--     factorization into two proper subgroups has an MLS. This is the open part of the
--     MLS conjecture (stated by the source, arXiv:1908.04125, for all finite simple groups)
--     on a strictly smaller class. The conjecture is known for all finite simple groups of
--     order at most 10^12 except Ree(27), O'N, G2(7) and a few unitary groups (Rahimipour,
--     Ashrafi and Gholami, Exp. Math. 27 (2018); arXiv:1908.04125, Section 5). The class
--     is not empty: a GAP search finds no exact factorization of A_6 = PSL(2,9),
--     PSL(2,13), PSL(2,17), PSL(2,25) or PSU(3,3), while PSL(2,q) for q = 5, 7, 8, 11, 16,
--     19, 23, 27, A_8, PSL(3,3) and M_11 do factor exactly (so H1 applies to them at the
--     top step of the induction; their factors may still need H2).

namespace OMA.R_arxiv_1908_04125_R1

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (A B : Subgroup G), A ⊓ B = ⊥ →
    Nat.card A * Nat.card B = Nat.card G →
    (∃ α : List (Finset A), OMA.S_arxiv_1908_04125.IsLogSignature α ∧
      (α.map Finset.card).sum = (Nat.card A).factorization.sum (fun p β => β * p)) →
    (∃ β : List (Finset B), OMA.S_arxiv_1908_04125.IsLogSignature β ∧
      (β.map Finset.card).sum = (Nat.card B).factorization.sum (fun p β => β * p)) →
    ∃ γ : List (Finset G), OMA.S_arxiv_1908_04125.IsLogSignature γ ∧
      (γ.map Finset.card).sum = (Nat.card G).factorization.sum (fun p β => β * p)

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G → ¬ (Nat.card G).Prime →
    (∀ A B : Subgroup G, A ≠ ⊤ → B ≠ ⊤ → A ⊓ B = ⊥ → Nat.card A * Nat.card B ≠ Nat.card G) →
    ∃ α : List (Finset G), OMA.S_arxiv_1908_04125.IsLogSignature α ∧
      (α.map Finset.card).sum = (Nat.card G).factorization.sum (fun p β => β * p)

-- Blocks pushed forward along an embedding.
theorem forall₂_map_embedding {X Y : Type} (e : X ↪ Y) :
    ∀ (α : List (Finset X)) (l : List X),
      List.Forall₂ (fun a A => a ∈ A) l α →
        List.Forall₂ (fun a A => a ∈ A) (l.map e) (α.map (fun A => A.map e))
  | [], l, h => by
    rw [List.forall₂_nil_right_iff] at h
    subst h
    exact List.Forall₂.nil
  | A :: α, l, h => by
    cases l with
    | nil => cases h
    | cons a l =>
      rw [List.forall₂_cons] at h
      simp only [List.map_cons]
      exact List.Forall₂.cons (Finset.mem_map_of_mem e h.1)
        (forall₂_map_embedding e α l h.2)

-- Conversely, a choice of elements from pushed-forward blocks comes from the original blocks.
theorem forall₂_of_map_embedding {X Y : Type} (e : X ↪ Y) :
    ∀ (α : List (Finset X)) (l : List Y),
      List.Forall₂ (fun a A => a ∈ A) l (α.map (fun A => A.map e)) →
        ∃ l' : List X, List.Forall₂ (fun a A => a ∈ A) l' α ∧ l = l'.map e
  | [], l, h => by
    rw [List.map_nil, List.forall₂_nil_right_iff] at h
    exact ⟨[], List.Forall₂.nil, by simp [h]⟩
  | A :: α, l, h => by
    cases l with
    | nil => cases h
    | cons y l =>
      rw [List.map_cons, List.forall₂_cons] at h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp h.1
      obtain ⟨l', hl', rfl⟩ := forall₂_of_map_embedding e α l h.2
      exact ⟨x :: l', List.Forall₂.cons hx hl', rfl⟩

-- A choice from a concatenation of block lists splits accordingly.
theorem forall₂_append_split {X Y : Type} (R : X → Y → Prop) :
    ∀ (m₁ m₂ : List Y) (l : List X), List.Forall₂ R l (m₁ ++ m₂) →
      ∃ l₁ l₂ : List X, l = l₁ ++ l₂ ∧ List.Forall₂ R l₁ m₁ ∧ List.Forall₂ R l₂ m₂
  | [], m₂, l, h => ⟨[], l, rfl, List.Forall₂.nil, h⟩
  | b :: m₁, m₂, l, h => by
    cases l with
    | nil => cases h
    | cons a l =>
      rw [List.cons_append, List.forall₂_cons] at h
      obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := forall₂_append_split R m₁ m₂ l h.2
      exact ⟨a :: l₁, l₂, rfl, List.Forall₂.cons h.1 h₁, h₂⟩

-- The weight n ↦ sum of b_j p_j over n = prod p_j ^ b_j is additive.
theorem weight_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).factorization.sum (fun p β => β * p) =
      a.factorization.sum (fun p β => β * p) + b.factorization.sum (fun p β => β * p) := by
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

-- The product of a list of subgroup elements, computed in the ambient group.
theorem prod_map_subtype {G : Type} [Group G] (H : Subgroup G) (k : List H) :
    (k.map (⟨Subtype.val, Subtype.val_injective⟩ : H ↪ G)).prod = ((k.prod : H) : G) := by
  induction k with
  | nil => simp
  | cons h k ih =>
    simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, ih]
    rfl

-- A group of prime order p has the one-block signature [G] of length p.
theorem mls_of_prime {G : Type} [Group G] [Finite G] (hp : (Nat.card G).Prime) :
    ∃ α : List (Finset G), OMA.S_arxiv_1908_04125.IsLogSignature α ∧
      (α.map Finset.card).sum = (Nat.card G).factorization.sum (fun p β => β * p) := by
  have : Fintype G := Fintype.ofFinite G
  refine ⟨[Finset.univ], ?_, ?_⟩
  · intro g
    refine ⟨[g], ⟨List.Forall₂.cons (Finset.mem_univ g) List.Forall₂.nil, by simp⟩, ?_⟩
    rintro y ⟨hy, hyp⟩
    cases y with
    | nil => cases hy
    | cons a t =>
      rw [List.forall₂_cons, List.forall₂_nil_right_iff] at hy
      obtain ⟨_, rfl⟩ := hy
      simp only [List.prod_cons, List.prod_nil, mul_one] at hyp
      rw [hyp]
  · rw [hp.factorization, Finsupp.sum_single_index (zero_mul _)]
    simp [Nat.card_eq_fintype_card]

-- Extension lemma: an MLS of a normal subgroup and one of the quotient give an MLS of G.
theorem mls_of_normal {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hN : ∃ α : List (Finset N), OMA.S_arxiv_1908_04125.IsLogSignature α ∧
      (α.map Finset.card).sum = (Nat.card N).factorization.sum (fun p β => β * p))
    (hQ : ∃ β : List (Finset (G ⧸ N)), OMA.S_arxiv_1908_04125.IsLogSignature β ∧
      (β.map Finset.card).sum = (Nat.card (G ⧸ N)).factorization.sum (fun p β => β * p)) :
    ∃ γ : List (Finset G), OMA.S_arxiv_1908_04125.IsLogSignature γ ∧
      (γ.map Finset.card).sum = (Nat.card G).factorization.sum (fun p β => β * p) := by
  obtain ⟨α, hα, hαl⟩ := hN
  obtain ⟨β, hβ, hβl⟩ := hQ
  let σ : (G ⧸ N) ↪ G := ⟨Quotient.out, Quotient.out_injective⟩
  let ι : N ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  have hσ : ∀ q : G ⧸ N, ((σ q : G) : G ⧸ N) = q := fun q => QuotientGroup.out_eq' q
  -- the image of a product of section values in the quotient
  have hmkσ : ∀ k : List (G ⧸ N), (((k.map σ).prod : G) : G ⧸ N) = k.prod := by
    intro k
    induction k with
    | nil => simp
    | cons q k ih =>
      simp only [List.map_cons, List.prod_cons, QuotientGroup.mk_mul, ih, hσ]
  have hmkι : ∀ k : List N, (((k.map ι).prod : G) : G ⧸ N) = 1 := by
    intro k
    rw [QuotientGroup.eq_one_iff]
    induction k with
    | nil => simp
    | cons n k ih =>
      simp only [List.map_cons, List.prod_cons]
      exact N.mul_mem n.2 ih
  have hvalι : ∀ k : List N, ((k.map ι).prod : G) = ((k.prod : N) : G) :=
    prod_map_subtype N
  refine ⟨β.map (fun B => B.map σ) ++ α.map (fun A => A.map ι), ?_, ?_⟩
  · intro g
    obtain ⟨k₁, ⟨hk₁, hk₁p⟩, hk₁u⟩ := hβ (g : G ⧸ N)
    set x : G := (k₁.map σ).prod with hxdef
    have hx : ((x : G) : G ⧸ N) = (g : G ⧸ N) := by rw [hxdef, hmkσ, hk₁p]
    have hn : x⁻¹ * g ∈ N := QuotientGroup.eq.mp hx
    obtain ⟨k₂, ⟨hk₂, hk₂p⟩, hk₂u⟩ := hα ⟨x⁻¹ * g, hn⟩
    refine ⟨k₁.map σ ++ k₂.map ι, ⟨?_, ?_⟩, ?_⟩
    · exact List.rel_append (forall₂_map_embedding σ β k₁ hk₁)
        (forall₂_map_embedding ι α k₂ hk₂)
    · rw [List.prod_append, ← hxdef, hvalι, hk₂p]
      simp
    · rintro l ⟨hl, hlp⟩
      obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := forall₂_append_split _ _ _ l hl
      obtain ⟨m₁, hm₁, rfl⟩ := forall₂_of_map_embedding σ β l₁ h₁
      obtain ⟨m₂, hm₂, rfl⟩ := forall₂_of_map_embedding ι α l₂ h₂
      have hq : m₁.prod = (g : G ⧸ N) := by
        have := congrArg (fun y : G => (y : G ⧸ N)) hlp
        simp only [List.prod_append, QuotientGroup.mk_mul, hmkσ, hmkι, mul_one] at this
        exact this
      have e₁ : m₁ = k₁ := hk₁u m₁ ⟨hm₁, hq⟩
      subst e₁
      have hp2 : ((m₂.prod : N) : G) = x⁻¹ * g := by
        rw [List.prod_append, ← hxdef, hvalι] at hlp
        rw [← hlp]
        group
      have e₂ : m₂ = k₂ := hk₂u m₂ ⟨hm₂, Subtype.ext hp2⟩
      subst e₂
      rfl
  · have hcard : Nat.card G = Nat.card N * Nat.card (G ⧸ N) := (Subgroup.card_mul_index N).symm
    have h0 : Nat.card N ≠ 0 := Nat.card_pos.ne'
    have h0' : Nat.card (G ⧸ N) ≠ 0 := Nat.card_pos.ne'
    rw [hcard, weight_mul h0 h0', List.map_append, List.sum_append, List.map_map,
      List.map_map, add_comm]
    congr 1
    · rw [← hαl]
      congr 1
      apply List.map_congr_left
      intro A _
      simp
    · rw [← hβl]
      congr 1
      apply List.map_congr_left
      intro B _
      simp

-- The main theorem: strong induction on the order of the group.
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1908_04125.main := by
  intro h1 h2
  suffices H : ∀ n : ℕ, ∀ (G : Type) [Group G] [Finite G], Nat.card G = n →
      ∃ α : List (Finset G), OMA.S_arxiv_1908_04125.IsLogSignature α ∧
        (α.map Finset.card).sum = (Nat.card G).factorization.sum (fun p β => β * p) by
    intro G _ _
    exact H _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hn
  rcases subsingleton_or_nontrivial G with hG | hG
  · refine ⟨[], ?_, ?_⟩
    · intro g
      refine ⟨[], ⟨List.Forall₂.nil, Subsingleton.elim _ _⟩, ?_⟩
      rintro y ⟨hy, _⟩
      exact List.forall₂_nil_right_iff.mp hy
    · simp [Nat.card_unique]
  · by_cases hs : IsSimpleGroup G
    · by_cases hp : (Nat.card G).Prime
      · exact mls_of_prime hp
      · by_cases hf : ∃ A B : Subgroup G, A ≠ ⊤ ∧ B ≠ ⊤ ∧ A ⊓ B = ⊥ ∧
            Nat.card A * Nat.card B = Nat.card G
        · obtain ⟨A, B, hA, hB, hAB, hcard⟩ := hf
          have hAlt : Nat.card A < Nat.card G :=
            lt_of_le_of_ne (Subgroup.card_le_card_group A)
              (fun h => hA ((Subgroup.card_eq_iff_eq_top A).mp h))
          have hBlt : Nat.card B < Nat.card G :=
            lt_of_le_of_ne (Subgroup.card_le_card_group B)
              (fun h => hB ((Subgroup.card_eq_iff_eq_top B).mp h))
          exact h1 G A B hAB hcard (ih _ (hn ▸ hAlt) A rfl) (ih _ (hn ▸ hBlt) B rfl)
        · refine h2 G hs hp fun A B hA hB hAB hcard => hf ⟨A, B, hA, hB, hAB, hcard⟩
    · obtain ⟨N, hNn, hbot, htop⟩ : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
        by_contra hc
        apply hs
        refine IsSimpleGroup.mk fun H hH => ?_
        by_cases hb : H = ⊥
        · exact Or.inl hb
        · by_cases ht : H = ⊤
          · exact Or.inr ht
          · exact absurd ⟨H, hH, hb, ht⟩ hc
      have hcard : Nat.card N * Nat.card (G ⧸ N) = Nat.card G := Subgroup.card_mul_index N
      have hN1 : 1 < Nat.card N := (Subgroup.one_lt_card_iff_ne_bot N).mpr hbot
      have hNlt : Nat.card N < Nat.card G :=
        lt_of_le_of_ne (Subgroup.card_le_card_group N)
          (fun h => htop ((Subgroup.card_eq_iff_eq_top N).mp h))
      have hQ0 : 0 < Nat.card (G ⧸ N) := Nat.card_pos
      have hQlt : Nat.card (G ⧸ N) < Nat.card G := by
        rw [← hcard]
        exact lt_mul_of_one_lt_left hQ0 hN1
      exact mls_of_normal N (ih _ (hn ▸ hNlt) N rfl) (ih _ (hn ▸ hQlt) (G ⧸ N) rfl)

end OMA.R_arxiv_1908_04125_R1
