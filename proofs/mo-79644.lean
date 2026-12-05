import OMAStatements.S_mo_79644

namespace OMA.S_mo_79644_proof

open OMA.S_mo_79644

private def K (G : Subgroup (Equiv.Perm ℕ)) (n : ℕ) : Set ((ℕ × ℕ) → Bool) :=
  { f |
    (∀ a < n, f (a, a) = false) ∧
    (∀ a < n, ∀ b < n, ∀ c < n, f (a, b) = true → f (b, c) = true → f (a, c) = true) ∧
    (∀ a < n, ∀ b < n, a ≠ b → f (a, b) = true ∨ f (b, a) = true) ∧
    (∀ (g : G) (a b c d : ℕ), a < n → b < n → c < n → d < n →
      g.val a = c → g.val b = d → f (a, b) = f (c, d)) }

private lemma isClosed_K (G : Subgroup (Equiv.Perm ℕ)) (n : ℕ) : IsClosed (K G n) := by
  have h1 : IsClosed { f : (ℕ × ℕ) → Bool | ∀ a < n, f (a, a) = false } := by
    have : { f : (ℕ × ℕ) → Bool | ∀ a < n, f (a, a) = false } =
        ⋂ (a : ℕ) (_ : a < n), { f : (ℕ × ℕ) → Bool | f (a, a) = false } := by
      ext f; simp
    rw [this]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply (a, a)) continuous_const
  have h2 : IsClosed { f : (ℕ × ℕ) → Bool |
      ∀ a < n, ∀ b < n, ∀ c < n, f (a, b) = true → f (b, c) = true → f (a, c) = true } := by
    have : { f : (ℕ × ℕ) → Bool |
        ∀ a < n, ∀ b < n, ∀ c < n, f (a, b) = true → f (b, c) = true → f (a, c) = true } =
        ⋂ (a : ℕ) (_ : a < n) (b : ℕ) (_ : b < n) (c : ℕ) (_ : c < n),
          ({ f : (ℕ × ℕ) → Bool | f (a, b) = false } ∪
           { f : (ℕ × ℕ) → Bool | f (b, c) = false }) ∪
           { f : (ℕ × ℕ) → Bool | f (a, c) = true } := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
      constructor
      · intro h a ha b hb c hc
        have := h a ha b hb c hc
        cases hab : f (a, b) <;> cases hbc : f (b, c) <;> cases hac : f (a, c) <;> simp_all
      · intro h a ha b hb c hc hab hbc
        have := h a ha b hb c hc
        simp_all
    rw [this]
    refine isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_iInter fun c => isClosed_iInter fun _ => ?_
    exact ((isClosed_eq (continuous_apply (a, b)) continuous_const).union
      (isClosed_eq (continuous_apply (b, c)) continuous_const)).union
      (isClosed_eq (continuous_apply (a, c)) continuous_const)
  have h3 : IsClosed { f : (ℕ × ℕ) → Bool |
      ∀ a < n, ∀ b < n, a ≠ b → f (a, b) = true ∨ f (b, a) = true } := by
    have : { f : (ℕ × ℕ) → Bool |
        ∀ a < n, ∀ b < n, a ≠ b → f (a, b) = true ∨ f (b, a) = true } =
        ⋂ (a : ℕ) (_ : a < n) (b : ℕ) (_ : b < n) (_ : a ≠ b),
          { f : (ℕ × ℕ) → Bool | f (a, b) = true } ∪
          { f : (ℕ × ℕ) → Bool | f (b, a) = true } := by
      ext f; simp
    rw [this]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_iInter fun _ =>
        (isClosed_eq (continuous_apply (a, b)) continuous_const).union
          (isClosed_eq (continuous_apply (b, a)) continuous_const)
  have h4 : IsClosed { f : (ℕ × ℕ) → Bool |
      ∀ (g : G) (a b c d : ℕ), a < n → b < n → c < n → d < n →
        g.val a = c → g.val b = d → f (a, b) = f (c, d) } := by
    have : { f : (ℕ × ℕ) → Bool |
        ∀ (g : G) (a b c d : ℕ), a < n → b < n → c < n → d < n →
          g.val a = c → g.val b = d → f (a, b) = f (c, d) } =
        ⋂ (g : G) (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ)
          (_ : a < n) (_ : b < n) (_ : c < n) (_ : d < n)
          (_ : g.val a = c) (_ : g.val b = d),
          { f : (ℕ × ℕ) → Bool | f (a, b) = f (c, d) } := by
      ext f; simp
    rw [this]
    exact isClosed_iInter fun _ => isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_iInter fun c => isClosed_iInter fun d =>
      isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply (a, b)) (continuous_apply (c, d))
  exact h1.inter (h2.inter (h3.inter h4))

private lemma K_nonempty (G : Subgroup (Equiv.Perm ℕ)) (n : ℕ) (hW : Window G n) :
    (K G n).Nonempty := by
  classical
  rcases hW with ⟨r, ⟨hirr, htrans, htot⟩, hinv⟩
  refine ⟨fun p => if h : p.1 < n ∧ p.2 < n then decide (r ⟨p.1, h.1⟩ ⟨p.2, h.2⟩) else false,
    ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp [ha, hirr ⟨a, ha⟩]
  · intro a ha b hb c hc hab hbc
    simp only [ha, hb, hc, and_self, ↓reduceDIte, decide_eq_true_eq] at hab hbc ⊢
    exact htrans ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hbc
  · intro a ha b hb hab
    simp only [ha, hb, and_self, ↓reduceDIte, decide_eq_true_eq]
    apply htot ⟨a, ha⟩ ⟨b, hb⟩
    intro h
    exact hab (congrArg Fin.val h)
  · intro g a b c d ha hb hc hd hgc hgd
    simp only [ha, hb, hc, hd, and_self, ↓reduceDIte]
    exact decide_eq_decide.mpr (hinv g ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ hgc hgd)

private lemma K_anti (G : Subgroup (Equiv.Perm ℕ)) (n : ℕ) : K G (n + 1) ⊆ K G n := by
  intro f ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    exact h1 a (Nat.lt_succ_of_lt ha)
  · intro a ha b hb c hc
    exact h2 a (Nat.lt_succ_of_lt ha) b (Nat.lt_succ_of_lt hb) c (Nat.lt_succ_of_lt hc)
  · intro a ha b hb
    exact h3 a (Nat.lt_succ_of_lt ha) b (Nat.lt_succ_of_lt hb)
  · intro g a b c d ha hb hc hd
    exact h4 g a b c d (Nat.lt_succ_of_lt ha) (Nat.lt_succ_of_lt hb)
      (Nat.lt_succ_of_lt hc) (Nat.lt_succ_of_lt hd)

end OMA.S_mo_79644_proof

theorem OMA.solution : type_of% @OMA.S_mo_79644.main := by
  intro G
  constructor
  · rintro ⟨r, ⟨hirr, htrans, htot⟩, hinv⟩ n
    refine ⟨fun a b => r a.val b.val, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x
      exact hirr x.val
    · intro x y z hxy hyz
      exact htrans x.val y.val z.val hxy hyz
    · intro x y hxy
      exact htot x.val y.val (fun h => hxy (Fin.ext h))
    · intro g a b c d hgc hgd
      dsimp only
      rw [← hgc, ← hgd]
      exact hinv g a.val b.val
  · intro hW
    have hne : (⋂ n : ℕ, OMA.S_mo_79644_proof.K G n).Nonempty :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (OMA.S_mo_79644_proof.K G)
        (OMA.S_mo_79644_proof.K_anti G)
        (fun n => OMA.S_mo_79644_proof.K_nonempty G n (hW n))
        (OMA.S_mo_79644_proof.isClosed_K G 0).isCompact
        (OMA.S_mo_79644_proof.isClosed_K G)
    rcases hne with ⟨f, hf⟩
    rw [Set.mem_iInter] at hf
    refine ⟨fun x y => f (x, y) = true, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x hx
      have h := (hf (x + 1)).1 x (Nat.lt_succ_self x)
      rw [h] at hx
      exact Bool.false_ne_true hx
    · intro x y z hxy hyz
      let N := max x (max y z) + 1
      have hx : x < N := Nat.lt_succ_of_le (le_max_left _ _)
      have hy : y < N := Nat.lt_succ_of_le (le_trans (le_max_left _ _) (le_max_right _ _))
      have hz : z < N := Nat.lt_succ_of_le (le_trans (le_max_right _ _) (le_max_right _ _))
      exact (hf N).2.1 x hx y hy z hz hxy hyz
    · intro x y hxy
      let N := max x y + 1
      have hx : x < N := Nat.lt_succ_of_le (le_max_left _ _)
      have hy : y < N := Nat.lt_succ_of_le (le_max_right _ _)
      exact (hf N).2.2.1 x hx y hy hxy
    · intro g x y
      let N := max (max x y) (max (g.val x) (g.val y)) + 1
      have hx : x < N := Nat.lt_succ_of_le (le_trans (le_max_left _ _) (le_max_left _ _))
      have hy : y < N := Nat.lt_succ_of_le (le_trans (le_max_right _ _) (le_max_left _ _))
      have hgx : g.val x < N := Nat.lt_succ_of_le (le_trans (le_max_left _ _) (le_max_right _ _))
      have hgy : g.val y < N := Nat.lt_succ_of_le (le_trans (le_max_right _ _) (le_max_right _ _))
      have heq := (hf N).2.2.2 g x y (g.val x) (g.val y) hx hy hgx hgy rfl rfl
      dsimp only
      rw [heq]
