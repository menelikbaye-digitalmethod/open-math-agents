import FormalConjectures.Wikipedia.LeinsterGroup

open DihedralGroup Subgroup in
open scoped Classical in
theorem OMA.solution : type_of% @LeinsterGroup.exists_nonabelian_leinster_group := by
  let D := DihedralGroup 3
  let C := Multiplicative (ZMod 5)
  let T := {H : Subgroup (D × C) // H.Normal}
  refine ⟨D × C, inferInstance, inferInstance, ?_,
    fun h => absurd (congrArg Prod.fst (h (.r 1, 1) (.sr 0, 1))) (by decide)⟩
  let sgn : D →* ℤˣ := MonoidHom.mk' (fun | r _ => 1 | sr _ => -1) (by decide)
  let R := sgn.ker
  have hR : Nat.card R = 3 := by
    rw [Nat.card_congr (.subtypeEquivRight fun _ => MonoidHom.mem_ker), Nat.card_eq_fintype_card]; decide
  have hC : Nat.card C = 5 := by simp [C]
  have : Fact (Nat.card C).Prime := ⟨hC ▸ Nat.prime_five⟩
  have hD (N : Subgroup D) [hN : N.Normal] : N = ⊥ ∨ N = R ∨ N = ⊤ := by
    by_cases h : N ≤ R
    · rcases Nat.prime_three.eq_one_or_self_of_dvd _ (hR ▸ card_dvd_of_le h) with e | e
      exacts [.inl (N.eq_bot_of_card_eq e), .inr (.inl (eq_of_le_of_card_ge h (by omega)))]
    · obtain ⟨g, hg, hs⟩ := SetLike.not_le_iff_exists.1 h
      refine .inr (.inr (N.eq_top_iff'.2 fun y => ?_))
      rcases (by decide : ∀ g y : D, sgn g ≠ 1 → ∃ a, y = a * g * a⁻¹ ∨ y = a * g * a⁻¹ * g)
        g y hs with ⟨a, rfl | rfl⟩
      exacts [hN.conj_mem _ hg _, N.mul_mem (hN.conj_mem _ hg _) hg]
  let mk (N : Subgroup D) [N.Normal] K : T := ⟨N.prod K, inferInstance⟩
  have huniv : (Finset.univ : Finset T) = {mk ⊥ ⊥, mk ⊥ ⊤, mk R ⊥, mk R ⊤, mk ⊤ ⊥, mk ⊤ ⊤} := by
    ext ⟨H, _⟩
    let a := H.comap (.inl D C); let b := H.comap (.inr D C)
    have hs : H = a.prod b := by
      ext ⟨x, y⟩
      refine ⟨fun h => ?_, fun ⟨hx, hy⟩ => by simpa using H.mul_mem hx hy⟩
      have hy : ((1 : D), y) ∈ H := (by decide : ∀ z : D × C, z ^ 6 = (1, z.2)) (x, y) ▸ H.pow_mem h 6
      exact ⟨by simpa [a] using H.mul_mem h (H.inv_mem hy), hy⟩
    rcases hD a with h1 | h1 | h1 <;> rcases b.eq_bot_or_eq_top_of_prime_card with h2 | h2 <;>
      simp [T, Subtype.ext_iff, mk, hs, h1, h2]
  have hc (N : Subgroup D) (K : Subgroup C) : Nat.card (N.prod K) = Nat.card N * Nat.card K := by
    rw [Nat.card_congr (N.prodEquiv K).toEquiv, Nat.card_prod]
  have hns {x : T} {t : Finset T} (h : ∀ y ∈ t, Nat.card x.1 ≠ Nat.card y.1) : x ∉ t := (h _ · rfl)
  unfold LeinsterGroup.IsLeinster
  rw [huniv, ← Nat.card_eq_fintype_card, Nat.card_prod]
  repeat rw [Finset.sum_insert]
  all_goals (try refine hns ?_); simp [-Nat.card_eq_fintype_card, mk, hc, hR, hC, D, nat_card]
