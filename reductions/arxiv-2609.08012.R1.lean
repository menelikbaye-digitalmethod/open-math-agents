import OMAStatements.S_arxiv_2609_08012
import Mathlib

/-!
# Reduction of arxiv-2609.08012: complete t = 1 proof and graph/hypergraph split for t ≥ 2

Proves `OMA.S_arxiv_2609_08012.main` unconditionally for `t = 1` across all `r ≥ 2`, `n ≥ r`,
`d ≥ 0`, `host`, and `tree` by showing `tree = {Finset.univ}` and counting the `r!`
embeddings `Fin r ↪ Fin n` per `r`-edge of `host` (`labelledCopies = r! * host.card`).
Splits `2 ≤ t` into `r = 2` (`H1`) and `3 ≤ r` (`H2`).
-/

namespace OMA.R_arxiv_2609_08012_R1

open OMA.S_arxiv_2609_08012

private lemma t1_tree_eq_univ {r : ℕ} (hr : 2 ≤ r)
    (tree : Finset (Finset (Fin (1 + r - 1)))) (htree : IsTightTree r 1 tree) :
    tree = {Finset.univ} := by
  obtain ⟨hunif, _, order, hmap, _⟩ := htree
  have htree_card : tree.card = 1 := by
    rw [← hmap, Finset.card_map, Finset.card_fin]
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp htree_card
  have he₀_mem : e₀ ∈ tree := by rw [he₀]; exact Finset.mem_singleton_self e₀
  have he₀_card : e₀.card = r := hunif e₀ he₀_mem
  have he₀_univ : e₀ = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [he₀_card, Fintype.card_fin]
    omega
  rw [he₀, he₀_univ]

private lemma card_emb_image_eq_factorial {n r : ℕ} (e : Finset (Fin n)) (he : e.card = r) :
    (Finset.univ.filter (fun f : Fin r ↪ Fin n => Finset.univ.map f = e)).card = r.factorial := by
  have heq : {f : Fin r ↪ Fin n // Finset.univ.map f = e} ≃ (Fin r ≃ e) :=
    { toFun := fun ⟨f, hf⟩ =>
        Equiv.ofBijective
          (fun i => ⟨f i, by rw [← hf]; exact Finset.mem_map_of_mem f (Finset.mem_univ i)⟩)
          (by
            constructor
            · intro i j hij
              exact f.injective (congrArg Subtype.val hij)
            · rintro ⟨x, hx⟩
              rw [← hf, Finset.mem_map] at hx
              obtain ⟨i, _, hi⟩ := hx
              exact ⟨i, Subtype.ext hi⟩)
      invFun := fun g =>
        ⟨⟨fun i => (g i).1, fun i j hij => g.injective (Subtype.ext hij)⟩,
          by
            ext x
            simp only [Finset.mem_map, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩; exact (g i).2
            · intro hx; exact ⟨g.symm ⟨x, hx⟩, congrArg Subtype.val (g.apply_symm_apply ⟨x, hx⟩)⟩⟩
      left_inv := fun ⟨f, hf⟩ => by ext i; rfl
      right_inv := fun g => by ext i; rfl }
  have hcard : Fintype.card {f : Fin r ↪ Fin n // Finset.univ.map f = e} =
      (Finset.univ.filter (fun f : Fin r ↪ Fin n => Finset.univ.map f = e)).card := by
    rw [Fintype.card_subtype]
  rw [← hcard, Fintype.card_congr heq]
  have he_equiv : (Fin r ≃ e) ≃ Equiv.Perm (Fin r) :=
    Equiv.equivCongr (Equiv.refl _) (Fintype.equivFinOfCardEq (by simp [he])).symm |>.symm
  rw [Fintype.card_congr he_equiv, Fintype.card_perm, Fintype.card_fin]

private lemma labelledCopies_t1 {n r : ℕ} (hr : 2 ≤ r)
    (host : Finset (Finset (Fin n))) (hhost : IsUniform r host)
    (tree : Finset (Finset (Fin (1 + r - 1)))) (htree : IsTightTree r 1 tree) :
    labelledCopies tree host = r.factorial * host.card := by
  classical
  have htree_eq := t1_tree_eq_univ hr tree htree
  have hlen : 1 + r - 1 = r := by omega
  let eFin : Fin (1 + r - 1) ≃ Fin r := finCongr hlen
  have heq_sub : {f : Fin (1 + r - 1) ↪ Fin n // ∀ e ∈ tree, e.map f ∈ host} ≃
      {f : Fin r ↪ Fin n // Finset.univ.map f ∈ host} :=
    { toFun := fun ⟨f, hf⟩ =>
        ⟨eFin.symm.toEmbedding.trans f, by
          have hmem : (Finset.univ : Finset (Fin (1 + r - 1))) ∈ tree := by
            rw [htree_eq]; exact Finset.mem_singleton_self _
          have hmap := hf Finset.univ hmem
          have himg : (Finset.univ : Finset (Fin r)).map (eFin.symm.toEmbedding.trans f) =
              Finset.univ.map f := by
            ext x
            simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.trans_apply,
              Equiv.coe_toEmbedding, true_and]
            constructor
            · rintro ⟨i, rfl⟩; exact ⟨eFin.symm i, rfl⟩
            · rintro ⟨j, rfl⟩; exact ⟨eFin j, by simp⟩
          rwa [himg]⟩
      invFun := fun ⟨f', hf'⟩ =>
        ⟨eFin.toEmbedding.trans f', by
          intro e he
          rw [htree_eq, Finset.mem_singleton] at he
          subst he
          have himg : (Finset.univ : Finset (Fin (1 + r - 1))).map (eFin.toEmbedding.trans f') =
              Finset.univ.map f' := by
            ext x
            simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.trans_apply,
              Equiv.coe_toEmbedding, true_and]
            constructor
            · rintro ⟨i, rfl⟩; exact ⟨eFin i, rfl⟩
            · rintro ⟨j, rfl⟩; exact ⟨eFin.symm j, by simp⟩
          rwa [himg]⟩
      left_inv := fun ⟨f, _⟩ => by ext i; simp [eFin]
      right_inv := fun ⟨f', _⟩ => by ext i; simp [eFin] }
  unfold labelledCopies
  rw [Nat.card_congr heq_sub, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let S := Finset.univ.filter (fun f : Fin r ↪ Fin n => Finset.univ.map f ∈ host)
  have hpart := Finset.card_eq_sum_card_fiberwise (f := fun f : Fin r ↪ Fin n => Finset.univ.map f)
    (s := S) (t := host) (fun f hf => (Finset.mem_filter.mp hf).2)
  change S.card = r.factorial * host.card
  rw [hpart]
  have hfib : ∀ e ∈ host, (S.filter (fun f => Finset.univ.map f = e)).card = r.factorial := by
    intro e he
    have hfilt : S.filter (fun f => Finset.univ.map f = e) =
        Finset.univ.filter (fun f : Fin r ↪ Fin n => Finset.univ.map f = e) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨h ▸ he, h⟩
    rw [hfilt]
    exact card_emb_image_eq_factorial e (hhost e he)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma t1_case (n r : ℕ) (hr : 2 ≤ r) (d : ℝ)
    (host : Finset (Finset (Fin n))) (hhost : IsUniform r host)
    (hcard : d / (r : ℝ) * (n.choose (r - 1) : ℝ) ≤ (host.card : ℝ))
    (tree : Finset (Finset (Fin (1 + r - 1)))) (htree : IsTightTree r 1 tree) :
    ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * fallingFactorial d 1 ≤
      (labelledCopies tree host : ℝ) := by
  rw [labelledCopies_t1 hr host hhost tree htree]
  have hff : fallingFactorial d 1 = d := by simp [fallingFactorial]
  rw [hff]
  have hr_pos : (0 : ℝ) < r := by positivity
  have hfact : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
    have h1 : r = (r - 1) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ]
    push_cast
    have hcast : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast h1.symm
    rw [hcast]
  rw [Nat.cast_mul, hfact]
  have hmul := mul_le_mul_of_nonneg_left hcard (by positivity : (0 : ℝ) ≤ (r : ℝ) * ((r - 1).factorial : ℝ))
  have hlhs : (r : ℝ) * ((r - 1).factorial : ℝ) * (d / (r : ℝ) * (n.choose (r - 1) : ℝ)) =
      ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * d := by
    field_simp [hr_pos.ne']
  linarith

def H1 : Prop :=
  ∀ (n t : ℕ), 2 ≤ n → 2 ≤ t →
    ∀ (d : ℝ), ((t - 1 : ℕ) : ℝ) ≤ d →
    ∀ (host : Finset (Finset (Fin n))), IsUniform 2 host →
      d / (2 : ℝ) * (n.choose 1 : ℝ) ≤ (host.card : ℝ) →
    ∀ (tree : Finset (Finset (Fin (t + 2 - 1)))), IsTightTree 2 t tree →
      ((1 : ℕ).factorial : ℝ) * (n.choose 1 : ℝ) * fallingFactorial d t ≤
        (labelledCopies tree host : ℝ)

def H2 : Prop :=
  ∀ (n r t : ℕ), 3 ≤ r → r ≤ n → 2 ≤ t →
    ∀ (d : ℝ), ((t - 1 : ℕ) : ℝ) ≤ d →
    ∀ (host : Finset (Finset (Fin n))), IsUniform r host →
      d / (r : ℝ) * (n.choose (r - 1) : ℝ) ≤ (host.card : ℝ) →
    ∀ (tree : Finset (Finset (Fin (t + r - 1)))), IsTightTree r t tree →
      ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * fallingFactorial d t ≤
        (labelledCopies tree host : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_08012.main := by
  intro h1 h2 n r t hr hrn ht d hd host hhost hcard tree htree
  by_cases ht1 : t = 1
  · subst ht1
    exact t1_case n r hr d host hhost hcard tree htree
  · have ht2 : 2 ≤ t := by omega
    by_cases hr2 : r = 2
    · subst hr2
      exact h1 n t hrn ht2 d hd host hhost hcard tree htree
    · exact h2 n r t (by omega) hrn ht2 d hd host hhost hcard tree htree

end OMA.R_arxiv_2609_08012_R1
