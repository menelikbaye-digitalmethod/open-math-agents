import OMAStatements.S_mo_408513

open OMA.S_mo_408513

namespace MO408513Proof

private lemma upper_bound :
    ∀ m n : ℕ, 1 < m → m < n →
      ∀ F : Finset (Finset (Fin n)), IsLinearUniformFamily n m F →
        F.card * (m * (m - 1)) ≤ n * (n - 1) := by
  intro m n _ _ F ⟨hcard, hinter⟩
  have hdisj : Set.PairwiseDisjoint (F : Set (Finset (Fin n))) Finset.offDiag := by
    intro A hA B hB hAB
    rw [Function.onFun, Finset.disjoint_left]
    intro ⟨x, y⟩ hx hy
    rw [Finset.mem_offDiag] at hx hy
    have hsub : ({x, y} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by tauto, by tauto⟩
    have h2 : ({x, y} : Finset (Fin n)).card = 2 := Finset.card_pair hx.2.2
    have hle := Finset.card_le_card hsub
    have h1 := hinter A hA B hB hAB
    omega
  have hsub_univ : F.biUnion Finset.offDiag ⊆ (Finset.univ : Finset (Fin n)).offDiag := by
    intro ⟨x, y⟩ hxy
    rw [Finset.mem_biUnion] at hxy
    rcases hxy with ⟨A, _, hA⟩
    rw [Finset.mem_offDiag] at hA ⊢
    exact ⟨Finset.mem_univ x, Finset.mem_univ y, hA.2.2⟩
  have hcard_eq : ∀ s : Finset (Fin n), s.offDiag.card = s.card * (s.card - 1) := by
    intro s
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hsum : (F.biUnion Finset.offDiag).card = F.card * (m * (m - 1)) := by
    rw [Finset.card_biUnion (fun A hA B hB hAB => hdisj hA hB hAB)]
    calc ∑ A ∈ F, A.offDiag.card
        = ∑ _A ∈ F, m * (m - 1) := by
          refine Finset.sum_congr rfl fun A hA => ?_
          rw [hcard_eq, hcard A hA]
      _ = F.card * (m * (m - 1)) := by simp
  have hle := Finset.card_le_card hsub_univ
  rw [hsum, hcard_eq, Finset.card_univ, Fintype.card_fin] at hle
  exact hle

private def embed {m n q : ℕ} (hq : 0 < q) (hmqn : m * q ≤ n) (p : Fin m × ZMod q) : Fin n :=
  ⟨p.1.val * q + p.2.val, by
    have : NeZero q := ⟨hq.ne'⟩
    have hi : p.1.val + 1 ≤ m := p.1.isLt
    have hy : p.2.val < q := ZMod.val_lt p.2
    nlinarith⟩

private lemma embed_inj {m n q : ℕ} (hq : 0 < q) (hmqn : m * q ≤ n) :
    Function.Injective (embed hq hmqn) := by
  intro ⟨i₁, y₁⟩ ⟨i₂, y₂⟩ h
  have : NeZero q := ⟨hq.ne'⟩
  have hv : i₁.val * q + y₁.val = i₂.val * q + y₂.val := congrArg Fin.val h
  have hy₁ : y₁.val < q := ZMod.val_lt y₁
  have hy₂ : y₂.val < q := ZMod.val_lt y₂
  have hi : i₁.val = i₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : i₁.val + 1 ≤ i₂.val := hlt
      nlinarith
    · have : i₂.val + 1 ≤ i₁.val := hgt
      nlinarith
  have hy : y₁.val = y₂.val := by
    rw [hi] at hv
    omega
  exact Prod.ext (Fin.ext hi) (ZMod.val_injective q hy)

private lemma affine_lower_bound :
    ∀ m n q : ℕ, 1 < m → Nat.Prime q → m ≤ q → m * q ≤ n →
      ∃ F : Finset (Finset (Fin n)), IsLinearUniformFamily n m F ∧ F.card = q ^ 2 := by
  intro m n q hm hq hmq hmqn
  have : Fact q.Prime := ⟨hq⟩
  have hq0 : 0 < q := hq.pos
  let emb := embed hq0 hmqn
  have hembed : Function.Injective emb := embed_inj hq0 hmqn
  let line : ZMod q × ZMod q → Finset (Fin n) := fun ⟨a, b⟩ =>
    Finset.univ.image (fun i : Fin m => emb (i, a * (i.val : ZMod q) + b))
  have hline_inj : Function.Injective line := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have hpt : ∀ i : Fin m, a₁ * (i.val : ZMod q) + b₁ = a₂ * (i.val : ZMod q) + b₂ := by
      intro i
      have hi : emb (i, a₁ * (i.val : ZMod q) + b₁) ∈ line (a₂, b₂) := by
        rw [← h]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rcases Finset.mem_image.mp hi with ⟨j, _, hj⟩
      have heq := hembed hj
      have hij : j = i := congrArg Prod.fst heq
      subst hij
      exact (congrArg Prod.snd heq).symm
    have hb : b₁ = b₂ := by
      have h0 := hpt ⟨0, by omega⟩
      simpa using h0
    have ha : a₁ = a₂ := by
      have h1 := hpt ⟨1, hm⟩
      simp only [Nat.cast_one, mul_one, hb] at h1
      exact add_right_cancel h1
    exact Prod.ext ha hb
  refine ⟨Finset.univ.image line, ⟨?_, ?_⟩, ?_⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨⟨a, b⟩, _, rfl⟩
    rw [Finset.card_image_of_injective]
    · simp
    · intro i₁ i₂ h
      dsimp only at h
      exact congrArg Prod.fst (hembed h)
  · intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨⟨a₁, b₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨⟨a₂, b₂⟩, _, rfl⟩
    rw [Finset.card_le_one]
    intro x hx y hy
    rcases Finset.mem_inter.mp hx with ⟨hx₁, hx₂⟩
    rcases Finset.mem_inter.mp hy with ⟨hy₁, hy₂⟩
    rcases Finset.mem_image.mp hx₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨i₁', _, hx'⟩
    rcases Finset.mem_image.mp hy₁ with ⟨i₂, _, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨i₂', _, hy'⟩
    have e₁ := hembed hx'
    have e₂ := hembed hy'
    have hi₁ : i₁' = i₁ := congrArg Prod.fst e₁
    have hi₂ : i₂' = i₂ := congrArg Prod.fst e₂
    have hv₁ : a₁ * (i₁.val : ZMod q) + b₁ = a₂ * (i₁.val : ZMod q) + b₂ := by
      have := (congrArg Prod.snd e₁).symm
      rwa [hi₁] at this
    have hv₂ : a₁ * (i₂.val : ZMod q) + b₁ = a₂ * (i₂.val : ZMod q) + b₂ := by
      have := (congrArg Prod.snd e₂).symm
      rwa [hi₂] at this
    have hdiff : (a₁ - a₂) * ((i₁.val : ZMod q) - (i₂.val : ZMod q)) = 0 := by
      linear_combination hv₁ - hv₂
    rcases mul_eq_zero.mp hdiff with ha | hi
    · have ha' : a₁ = a₂ := sub_eq_zero.mp ha
      have hb' : b₁ = b₂ := by
        rw [ha'] at hv₁
        exact add_left_cancel hv₁
      exact absurd (by rw [ha', hb']) hAB
    · have hi' : (i₁.val : ZMod q) = (i₂.val : ZMod q) := sub_eq_zero.mp hi
      have hval : i₁.val = i₂.val := by
        have h1 := congrArg ZMod.val hi'
        rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (lt_of_lt_of_le i₁.isLt hmq),
          Nat.mod_eq_of_lt (lt_of_lt_of_le i₂.isLt hmq)] at h1
        exact h1
      have : i₁ = i₂ := Fin.ext hval
      subst this
      rfl
  · rw [Finset.card_image_of_injective _ hline_inj, Finset.card_univ, Fintype.card_prod,
      ZMod.card, sq]

private lemma bertrand_lower_bound :
    ∀ m n : ℕ, 1 < m → 2 * m ^ 2 ≤ n →
      ∃ F : Finset (Finset (Fin n)), IsLinearUniformFamily n m F ∧ n ^ 2 < 4 * m ^ 2 * F.card := by
  intro m n hm hn
  have hm0 : 0 < m := by omega
  set k := n / m
  have hk_ge : 2 * m ≤ k := (Nat.le_div_iff_mul_le hm0).mpr (by nlinarith)
  have hk2_ge : m ≤ k / 2 := by omega
  have hk2_ne : k / 2 ≠ 0 := by omega
  rcases Nat.exists_prime_lt_and_le_two_mul (k / 2) hk2_ne with ⟨q, hq, hq_gt, hq_le⟩
  have hmq : m ≤ q := by omega
  have hqk : q ≤ k := by omega
  have hmqn : m * q ≤ n :=
    calc m * q ≤ m * (n / m) := Nat.mul_le_mul_left m hqk
      _ ≤ n := Nat.mul_div_le n m
  rcases affine_lower_bound m n q hm hq hmq hmqn with ⟨F, hF, hFcard⟩
  refine ⟨F, hF, ?_⟩
  have hlt : n < m * (n / m + 1) := by
    have := Nat.div_add_mod n m
    have hmod : n % m < m := Nat.mod_lt n hm0
    nlinarith
  have h2q : k + 1 ≤ 2 * q := by omega
  have hn_lt : n < 2 * m * q := by
    calc n < m * (k + 1) := hlt
      _ ≤ m * (2 * q) := Nat.mul_le_mul_left m h2q
      _ = 2 * m * q := by ring
  rw [hFcard]
  nlinarith

theorem main_proof : type_of% @OMA.S_mo_408513.main :=
  ⟨upper_bound, affine_lower_bound, bertrand_lower_bound⟩

end MO408513Proof

theorem OMA.solution : type_of% @OMA.S_mo_408513.main := MO408513Proof.main_proof
