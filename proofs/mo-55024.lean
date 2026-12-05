import OMAStatements.S_mo_55024

namespace Mo55024

open Subgroup QuotientGroup

lemma card_mul_relIndex {G : Type*} [Group G] {K S : Subgroup G}
    (h : K ≤ S) : Nat.card K * K.relIndex S = Nat.card S := by
  simpa only [relIndex, Nat.card_congr (subgroupOfEquivOfLe h).toEquiv] using
    (K.subgroupOf S).card_mul_index

lemma central_order_p {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hp : IsPGroup p G) (S : Subgroup G) [S.Normal] (hS : S ≠ ⊥) :
    ∃ z, z ∈ S ∧ z ∈ center G ∧ orderOf z = p := by
  have hd : p ∣ Nat.card S := (hp.to_subgroup S).card_eq_or_dvd.resolve_left
    (fun h => hS ((S.card_eq_one).mp h))
  have hpConj := hp.of_equiv ConjAct.toConjAct
  obtain ⟨b, hb, hne⟩ := hpConj.exists_fixed_point_of_prime_dvd_card_of_fixed_point S hd
    (a := 1) (fun g => smul_one g)
  have hbz : (b : G) ∈ center G := by
    rw [mem_center_iff]
    intro g
    have hc := congrArg Subtype.val ((MulAction.mem_fixedPoints.mp hb) (ConjAct.toConjAct g))
    change g * (b : G) * g⁻¹ = (b : G) at hc
    exact mul_inv_eq_iff_eq_mul.mp hc
  let T := S ⊓ center G
  have hT : T ≠ ⊥ := by
    intro he
    have hmem : (b : G) ∈ T := ⟨b.property, hbz⟩
    rw [he, mem_bot] at hmem
    exact hne (Subtype.ext hmem.symm)
  have hdT := (hp.to_subgroup T).card_eq_or_dvd.resolve_left
    (fun h => hT ((T.card_eq_one).mp h))
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hdT
  exact ⟨z, z.property.1, z.property.2,
    (orderOf_injective T.subtype T.subtype_injective z).trans hz⟩

lemma extend {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hp : IsPGroup p G) (S K : Subgroup G) [S.Normal] [K.Normal]
    (hKS : K < S) :
    ∃ L : Subgroup G, L.Normal ∧ K ≤ L ∧ L ≤ S ∧ K.relIndex L = p ∧
      ∀ g x : G, x ∈ L → g * x * g⁻¹ * x⁻¹ ∈ K := by
  let q := mk' K
  let T := S.map q
  have : T.Normal := Subgroup.Normal.map inferInstance q (mk'_surjective K)
  have hT : T ≠ ⊥ := by
    intro h
    have hq : S ≤ q.ker := Subgroup.map_le_iff_le_comap.mp h.le
    exact hKS.not_ge (by simpa [q] using hq)
  obtain ⟨z, hzT, hzc, hz⟩ := central_order_p (hp.to_quotient K) T hT
  let Z := zpowers z
  have hZC : Z ≤ center (G ⧸ K) := zpowers_le_of_mem hzc
  have hZN : Z.Normal := ⟨fun a ha g => by
    rw [mem_center_iff.mp (hZC ha) g, mul_assoc, mul_inv_cancel, mul_one]
    exact ha⟩
  let L := Z.comap q
  have hKL : K ≤ L := le_comap_mk' _ _
  have hLS : L ≤ S := by
    have hle := Subgroup.comap_mono (f := q) (zpowers_le_of_mem hzT)
    change L ≤ (S.map (mk' K)).comap (mk' K) at hle
    simpa [sup_eq_right.mpr hKS.le] using hle
  refine ⟨L, hZN.comap q, hKL, hLS, ?_, ?_⟩
  · rw [← ker_mk' K, Subgroup.relIndex_ker]
    change Nat.card ((Z.comap q).map q) = p
    rw [Subgroup.map_comap_eq_self_of_surjective (mk'_surjective K) Z, Nat.card_zpowers, hz]
  · intro g x hx
    apply (eq_one_iff _).mp
    change q (g * x * g⁻¹ * x⁻¹) = 1
    have hcomm := mem_center_iff.mp (hZC (show q x ∈ Z from hx)) (q g)
    simp only [map_mul, map_inv]
    rw [hcomm]
    group

lemma chain {G : Type*} [Group G] [Finite G] {p n : ℕ} [Fact p.Prime]
    (hp : IsPGroup p G) (S : Subgroup G) [S.Normal] (hS : Nat.card S = p ^ n) :
    ∃ H : ℕ → Subgroup G, H 0 = ⊥ ∧ H n = S ∧ (∀ i, (H i).Normal) ∧
      ∀ i < n, H i ≤ H (i + 1) ∧ (H i).relIndex (H (i + 1)) = p ∧
        ∀ g x : G, x ∈ H (i + 1) → g * x * g⁻¹ * x⁻¹ ∈ H i := by
  classical
  have hpow : StrictMono (fun k : ℕ => p ^ k) := pow_right_strictMono₀ (Fact.out : p.Prime).one_lt
  have aux (k : ℕ) (hk : k ≤ n) :
      ∃ H : ℕ → Subgroup G, H 0 = ⊥ ∧ H k ≤ S ∧ Nat.card (H k) = p ^ k ∧
        (∀ i, (H i).Normal) ∧
        ∀ i < k, H i ≤ H (i + 1) ∧ (H i).relIndex (H (i + 1)) = p ∧
          ∀ g x : G, x ∈ H (i + 1) → g * x * g⁻¹ * x⁻¹ ∈ H i := by
    induction k with
    | zero =>
        exact ⟨fun _ => ⊥, rfl, bot_le, by simp, fun _ => inferInstance, by omega⟩
    | succ k ih =>
        obtain ⟨H, h0, hle, hc, hnormal, hstep⟩ := ih (by omega)
        have : (H k).Normal := hnormal k
        have hlt : H k < S := lt_of_le_of_ne hle (fun he => by
          have hec : Nat.card (H k) = Nat.card S := congrArg (fun K : Subgroup G => Nat.card K) he
          exact (hpow (show k < n by omega)).ne (hc.symm.trans (hec.trans hS)))
        obtain ⟨L, hLn, hKL, hLS, hi, ha⟩ := extend hp S (H k) hlt
        refine ⟨Function.update H (k + 1) L, by simp [Function.update, h0], by simpa,
          ?_, ?_, ?_⟩
        · rw [Function.update_self, ← card_mul_relIndex hKL, hc, hi, pow_succ]
        · intro i
          by_cases he : i = k + 1
          · subst i
            simpa using hLn
          · simpa [Function.update_of_ne he] using hnormal i
        · intro i hi'
          by_cases he : i = k
          · subst i
            simpa [Function.update_of_ne (show k ≠ k + 1 by omega)] using
              And.intro hKL (And.intro hi ha)
          · have hlt' : i < k := by omega
            simpa [Function.update_of_ne (show i ≠ k + 1 by omega),
              Function.update_of_ne (show i + 1 ≠ k + 1 by omega)] using hstep i hlt'
  obtain ⟨H, h0, hle, hc, hn, hstep⟩ := aux n le_rfl
  have htop : H n = S := by
    by_contra hne
    have hrel : (H n).relIndex S = 1 := by
      have hm := card_mul_relIndex hle
      rw [hS, ← hc] at hm
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (by simpa using hm)
    exact hne (le_antisymm hle (relIndex_eq_one.mp hrel))
  exact ⟨H, h0, htop, hn, hstep⟩

end Mo55024

open OMA.S_mo_55024 Mo55024 SemidirectProduct

theorem OMA.solution : type_of% @OMA.S_mo_55024.main := by
  intro G _ _ p n hp _ hG P hP
  have : Fact p.Prime := ⟨hp⟩
  let φ : P →* MulAut G := P.subtype
  let f : G →* G ⋊[φ] P := SemidirectProduct.inl
  let S := f.range
  have : S.Normal := by
    change (SemidirectProduct.inl (φ := φ)).range.Normal
    rw [range_inl_eq_ker_rightHom]
    infer_instance
  let _ : Finite (MulAut G) := Finite.of_injective (fun a : MulAut G => (a : G → G))
    DFunLike.coe_injective
  let _ : Finite (G ⋊[φ] P) := Finite.of_equiv (G × P) SemidirectProduct.equivProd.symm
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hP
  have hp' : IsPGroup p (G ⋊[φ] P) := IsPGroup.of_card (n := n + m) (by
    rw [SemidirectProduct.card, hG, hm, pow_add])
  have hf : Function.Injective f := inl_injective
  have hS : Nat.card S = p ^ n := by
    rw [← hG]
    exact Nat.card_congr (MonoidHom.ofInjective hf).toEquiv.symm
  obtain ⟨H, h0, hn, hnormal, hstep⟩ := chain hp' S hS
  refine ⟨fun i => (H i).comap f, ?_, ?_, fun i => (hnormal i).comap f, ?_⟩
  · change (H 0).comap f = ⊥
    rw [h0, MonoidHom.comap_bot, f.ker_eq_bot hf]
  · simp [hn, S]
  · intro i hi
    obtain ⟨hle, hri, hconj⟩ := hstep i hi
    have hiS : H (i + 1) ≤ S := by
      have hmono : ∀ j k : ℕ, j ≤ k → k ≤ n → H j ≤ H k := by
        intro j k
        induction k with
        | zero =>
            intro hj _
            have he : j = 0 := by omega
            rw [he]
        | succ k ih =>
            intro hj hk
            by_cases he : j = k + 1
            · rw [he]
            · exact (ih (by omega) (by omega)).trans (hstep k (by omega)).1
      rw [← hn]
      exact hmono (i + 1) n (by omega) le_rfl
    refine ⟨Subgroup.comap_mono hle, ?_, ?_⟩
    · rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq, inf_eq_right.mpr hiS, hri]
    · intro u x hx
      change f ((u : MulAut G) x * x⁻¹) ∈ H i
      rw [map_mul, map_inv]
      change SemidirectProduct.inl (φ := φ) (φ u x) * (f x)⁻¹ ∈ H i
      rw [inl_aut, map_inv]
      exact hconj (SemidirectProduct.inr u) (f x) hx
