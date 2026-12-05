import OMAStatements.S_mo_405065

open Subgroup

namespace OMAProof405065

universe u

theorem dmul_le (a b : ℕ) : (a*b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  classical
  calc (a*b).divisors.card ≤ ((a.divisors ×ˢ b.divisors).image (fun p => p.1*p.2)).card := by
        apply Finset.card_le_card
        intro k hk
        rw [Nat.mem_divisors] at hk
        obtain ⟨k1, k2, h1, h2, rfl⟩ := Nat.dvd_mul.mp hk.1
        rw [Finset.mem_image]
        refine ⟨(k1,k2), ?_, rfl⟩
        simp only [Finset.mem_product, Nat.mem_divisors]
        exact ⟨⟨h1, fun h => hk.2 (by simp [h])⟩, ⟨h2, fun h => hk.2 (by simp [h])⟩⟩
    _ ≤ _ := Finset.card_image_le.trans (Finset.card_product _ _).le

theorem uniq {G : Type*} [Group G] [Finite G] {q j e : ℕ} [hq : Fact q.Prime]
    (P R L : Subgroup G) (hPL : P ≤ L) (hRL : R ≤ L) (hN : L ≤ normalizer (P : Set G))
    (hP : Nat.card P = q^j) (hR : Nat.card R = q^j) (hL : Nat.card L = q^j * e) (he : ¬ q ∣ e) :
    R = P := by
  have hnorm : (P.subgroupOf L).Normal := (normal_subgroupOf_iff_le_normalizer hPL).mpr hN
  have cP : Nat.card (P.subgroupOf L) = q^j := by
    rw [Nat.card_congr (subgroupOfEquivOfLe hPL).toEquiv, hP]
  have cR : Nat.card (R.subgroupOf L) = q^j := by
    rw [Nat.card_congr (subgroupOfEquivOfLe hRL).toEquiv, hR]
  obtain ⟨S, hS⟩ := (IsPGroup.of_card cR).exists_le_sylow
  have hPS : P.subgroupOf L ≤ S := (IsPGroup.of_card cP).le_sylow_of_normal S
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have cS : Nat.card S = q^j := by
    rw [S.card_eq_multiplicity, hL, Nat.factorization_mul (by positivity [hq.out.pos]) he0,
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd he, hq.out.factorization_pow]
    simp
  have hSP : (S : Subgroup L) = P.subgroupOf L :=
    (eq_of_le_of_card_ge hPS (by rw [cS, cP])).symm
  have hRP : R ≤ P := by
    intro x hx
    have h1 : (⟨x, hRL hx⟩ : L) ∈ R.subgroupOf L := by simpa [mem_subgroupOf] using hx
    have h2 := hS h1
    rw [hSP] at h2
    simpa [mem_subgroupOf] using h2
  exact eq_of_le_of_card_ge hRP (by rw [hP, hR])

theorem conj_eq {G : Type*} [Group G] (Q : Subgroup G) (g g' : G)
    (h : Q.map (MulAut.conj g').toMonoidHom = Q.map (MulAut.conj g).toMonoidHom) :
    g⁻¹ * g' ∈ normalizer (Q : Set G) := by
  rw [mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    have : g' * x * g'⁻¹ ∈ Q.map (MulAut.conj g').toMonoidHom := ⟨x, hx, by simp⟩
    rw [h] at this
    obtain ⟨y, hy, hy'⟩ := this
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hy'
    have : g⁻¹ * g' * x * (g⁻¹ * g')⁻¹ = y := by
      have : g' * x * g'⁻¹ = g * y * g⁻¹ := hy'.symm
      calc g⁻¹ * g' * x * (g⁻¹ * g')⁻¹ = g⁻¹ * (g' * x * g'⁻¹) * g := by group
        _ = g⁻¹ * (g * y * g⁻¹) * g := by rw [this]
        _ = y := by group
    rw [this]; exact hy
  · intro hx
    have : g * (g⁻¹ * g' * x * (g⁻¹ * g')⁻¹) * g⁻¹ ∈ Q.map (MulAut.conj g).toMonoidHom :=
      ⟨_, hx, by simp⟩
    rw [← h] at this
    obtain ⟨y, hy, hy'⟩ := this
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hy'
    have : y = x := by
      have e1 : g * (g⁻¹ * g' * x * (g⁻¹ * g')⁻¹) * g⁻¹ = g' * x * g'⁻¹ := by group
      rw [e1] at hy'
      have := congrArg (fun z => g'⁻¹ * z * g') hy'
      simpa [mul_assoc] using this
    rw [← this]; exact hy

theorem step {G : Type u} [Group G] [Finite G] (q j m₀ : ℕ) [hq : Fact q.Prime]
    (hqm₀ : ¬ q ∣ m₀) (hm₀ : 0 < m₀) (hdvd : q^j * m₀ ∣ Nat.card G)
    (ih : ∀ (K : Type u) [Group K] [Finite K] (A : ℕ), A ≤ m₀ → 0 < A → A ∣ Nat.card K →
      A.divisors.card ≤ Nat.card {H : Subgroup K // Nat.card H ∣ A}) :
    m₀.divisors.card ≤ Nat.card {H : Subgroup G // Nat.card H ∣ q^j*m₀ ∧ q^j ∣ Nat.card H} := by
  classical
  obtain ⟨Q, hQ⟩ := Sylow.exists_subgroup_card_pow_prime q (dvd_trans (dvd_mul_right _ _) hdvd)
  set N := normalizer (Q : Set G) with hNdef
  set Q' := Q.subgroupOf N with hQ'def
  have hQN : Q ≤ N := le_normalizer
  have cQ' : Nat.card Q' = q^j := by rw [Nat.card_congr (subgroupOfEquivOfLe hQN).toEquiv, hQ]
  have cN : Nat.card N = Nat.card (N ⧸ Q') * q^j := by
    rw [card_eq_card_quotient_mul_card_subgroup Q', cQ']
  have cG : Nat.card G = Nat.card N * N.index := (card_mul_index N).symm
  set A := Nat.gcd m₀ (Nat.card (N ⧸ Q')) with hAdef
  have hApos : 0 < A := Nat.gcd_pos_of_pos_left _ hm₀
  have hIH := ih (N ⧸ Q') A (Nat.gcd_le_left _ hm₀) hApos (Nat.gcd_dvd_right _ _)
  set B := m₀ / A with hBdef
  have hAB : A * B = m₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hBdvd : B ∣ N.index := by
    have h1 : m₀ ∣ Nat.card (N ⧸ Q') * N.index := by
      have : q^j * m₀ ∣ q^j * (Nat.card (N ⧸ Q') * N.index) := by
        have e : q^j * (Nat.card (N ⧸ Q') * N.index) = Nat.card G := by rw [cG, cN]; ring
        rw [e]; exact hdvd
      exact Nat.dvd_of_mul_dvd_mul_left (by positivity [hq.out.pos]) this
    have hcop : Nat.Coprime B (Nat.card (N ⧸ Q') / A) := Nat.coprime_div_gcd_div_gcd hApos
    have h2 : A * B ∣ A * (Nat.card (N ⧸ Q') / A * N.index) := by
      rw [hAB, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]; exact h1
    exact hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hApos h2)
  have hidx : 0 < N.index := Nat.pos_of_ne_zero index_ne_zero_of_finite
  have hcount : m₀.divisors.card ≤ N.index * A.divisors.card := by
    calc m₀.divisors.card = (A*B).divisors.card := by rw [hAB]
      _ ≤ A.divisors.card * B.divisors.card := dmul_le A B
      _ ≤ A.divisors.card * N.index :=
          Nat.mul_le_mul_left _ ((Nat.card_divisors_le_self B).trans (Nat.le_of_dvd hidx hBdvd))
      _ = _ := mul_comm _ _
  refine hcount.trans ((Nat.mul_le_mul_left _ hIH).trans ?_)
  rw [show N.index = Nat.card (G ⧸ N) from rfl, ← Nat.card_prod]
  let H1 : Subgroup (N ⧸ Q') → Subgroup G := fun Hb => (Hb.comap (QuotientGroup.mk' Q')).map N.subtype
  have cH1 : ∀ Hb, Nat.card (H1 Hb) = Nat.card Hb * q^j := by
    intro Hb
    simp only [H1]
    rw [card_map_of_injective N.subtype_injective]
    have i1 := index_comap_of_surjective Hb (QuotientGroup.mk'_surjective Q')
    have c1 := card_mul_index (Hb.comap (QuotientGroup.mk' Q'))
    have c2 := card_mul_index Hb
    have hip : 0 < Hb.index := Nat.pos_of_ne_zero index_ne_zero_of_finite
    rw [i1] at c1
    apply Nat.eq_of_mul_eq_mul_right hip
    rw [c1, cN, ← c2]; ring
  have hQH1 : ∀ Hb, Q ≤ H1 Hb := by
    intro Hb x hx
    refine ⟨⟨x, hQN hx⟩, ?_, rfl⟩
    have hx' : (⟨x, hQN hx⟩ : N) ∈ Q' := by simpa [hQ'def, mem_subgroupOf] using hx
    show QuotientGroup.mk' Q' ⟨x, hQN hx⟩ ∈ Hb
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr hx']
    exact one_mem _
  have hH1N : ∀ Hb, H1 Hb ≤ N := fun Hb => map_subtype_le _
  have cconj : ∀ (g : G) (H : Subgroup G), Nat.card (H.map (MulAut.conj g).toMonoidHom) = Nat.card H :=
    fun g H => card_map_of_injective (MulAut.conj g).injective
  let F : (G ⧸ N) × {H : Subgroup (N ⧸ Q') // Nat.card H ∣ A} →
      {H : Subgroup G // Nat.card H ∣ q^j*m₀ ∧ q^j ∣ Nat.card H} :=
    fun p => ⟨(H1 p.2.1).map (MulAut.conj (Quotient.out p.1)).toMonoidHom, by
      rw [cconj, cH1, mul_comm]
      exact ⟨Nat.mul_dvd_mul_left _ (p.2.2.trans (Nat.gcd_dvd_left _ _)), dvd_mul_right _ _⟩⟩
  refine Nat.card_le_card_of_injective F ?_
  rintro ⟨c, Hb, hHb⟩ ⟨c', Hb', hHb'⟩ h
  simp only [F, Subtype.mk.injEq] at h
  set g := Quotient.out c
  set g' := Quotient.out c'
  have hnd : ¬ q ∣ Nat.card Hb := fun hd => hqm₀ (hd.trans (hHb.trans (Nat.gcd_dvd_left _ _)))
  have hu := uniq (q := q) (j := j) (e := Nat.card Hb)
    (Q.map (MulAut.conj g).toMonoidHom) (Q.map (MulAut.conj g').toMonoidHom)
    ((H1 Hb).map (MulAut.conj g).toMonoidHom) (map_mono (hQH1 Hb))
    (by rw [h]; exact map_mono (hQH1 Hb'))
    (by rw [← map_normalizer_eq_of_bijective _ (MulAut.conj g).bijective]; exact map_mono (hH1N Hb))
    (by rw [cconj, hQ]) (by rw [cconj, hQ]) (by rw [cconj, cH1, mul_comm]) hnd
  have hmem := conj_eq Q g g' hu
  have hcc : c = c' := by
    have := (QuotientGroup.eq (s := N)).mpr hmem
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
  subst hcc
  have h2 := map_injective (MulAut.conj g).injective h
  have h3 := comap_injective (QuotientGroup.mk'_surjective Q') (map_injective N.subtype_injective h2)
  subst h3
  rfl

theorem key (m : ℕ) : ∀ (G : Type u) [Group G] [Finite G], m ∣ Nat.card G →
    m.divisors.card ≤ Nat.card {H : Subgroup G // Nat.card H ∣ m} := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G _ _ hm
  rcases Nat.lt_trichotomy m 1 with h0 | rfl | h2
  · have : m = 0 := by omega
    subst this; simp
  · simp only [Nat.divisors_one, Finset.card_singleton]
    haveI : Nonempty {H : Subgroup G // Nat.card H ∣ 1} := ⟨⟨⊥, by simp⟩⟩
    exact Nat.card_pos
  · set q := m.minFac with hqdef
    have hq : q.Prime := Nat.minFac_prime (by omega)
    haveI := Fact.mk hq
    set b := m.factorization q with hbdef
    set m₀ := m / q^b with hm₀def
    have hmeq : q^b * m₀ = m := Nat.ordProj_mul_ordCompl_eq_self m q
    have hb : 1 ≤ b := (hq.dvd_iff_one_le_factorization (by omega)).mp (Nat.minFac_dvd m)
    have hqm₀ : ¬ q ∣ m₀ := Nat.not_dvd_ordCompl hq (by omega)
    have hm₀pos : 0 < m₀ := Nat.pos_of_ne_zero (by intro h; rw [h] at hmeq; omega)
    have hqb : 2 ≤ q^b := (hq.two_le).trans (Nat.le_self_pow (by omega) q)
    have hm₀lt : m₀ < m := by rw [← hmeq]; nlinarith
    have hcop : Nat.Coprime q m₀ := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqm₀
    have hdm : m.divisors.card = (b+1) * m₀.divisors.card := by
      rw [← hmeq, Nat.Coprime.card_divisors_mul (Nat.Coprime.pow_left _ hcop),
        Nat.divisors_prime_pow hq]
      simp
    have hTj : ∀ j : Fin (b+1), ∃ f : Fin m₀.divisors.card →
        {H : Subgroup G // Nat.card H ∣ q^(j:ℕ)*m₀ ∧ q^(j:ℕ) ∣ Nat.card H}, Function.Injective f := by
      intro j
      have hle := step (G := G) q j m₀ hqm₀ hm₀pos
        (dvd_trans (by rw [← hmeq]; exact Nat.mul_dvd_mul_right (pow_dvd_pow q (by omega)) _) hm)
        (fun K _ _ A hA hA0 hAK => ih A (by omega) K hAK)
      haveI : Fintype {H : Subgroup G // Nat.card H ∣ q^(j:ℕ)*m₀ ∧ q^(j:ℕ) ∣ Nat.card H} :=
        Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card] at hle
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m₀.divisors.card)
        (by simpa using hle)
      exact ⟨e, e.injective⟩
    choose f hf using hTj
    have hmemj : ∀ (j : Fin (b+1)) (H : Subgroup G), Nat.card H ∣ q^(j:ℕ)*m₀ → Nat.card H ∣ m := by
      intro j H h
      exact h.trans (by rw [← hmeq]; exact Nat.mul_dvd_mul_right (pow_dvd_pow q (by omega)) _)
    have hjle : ∀ (j j' : Fin (b+1)) (H : Subgroup G), q^(j:ℕ) ∣ Nat.card H →
        Nat.card H ∣ q^(j':ℕ)*m₀ → (j:ℕ) ≤ j' := by
      intro j j' H h1 h2
      have h3 : q^(j:ℕ) ∣ q^(j':ℕ) :=
        (Nat.Coprime.pow_left _ hcop).dvd_of_dvd_mul_right (h1.trans h2)
      exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp h3
    rw [hdm]
    have := Nat.card_le_card_of_injective (α := Fin (b+1) × Fin m₀.divisors.card)
      (β := {H : Subgroup G // Nat.card H ∣ m})
      (fun p => ⟨(f p.1 p.2).1, hmemj p.1 _ (f p.1 p.2).2.1⟩) (by
        rintro ⟨j, i⟩ ⟨j', i'⟩ h
        simp only [Subtype.mk.injEq] at h
        have hjj : j = j' := by
          apply Fin.ext
          apply le_antisymm
          · exact hjle j j' _ (f j i).2.2 (h ▸ (f j' i').2.1)
          · exact hjle j' j _ (f j' i').2.2 (h ▸ (f j i).2.1)
        subst hjj
        have := hf j (Subtype.ext h)
        subst this
        rfl)
    simpa [Nat.card_prod] using this

end OMAProof405065

theorem OMA.solution : type_of% @OMA.S_mo_405065.main := by
  intro G _ _
  exact (OMAProof405065.key _ G dvd_rfl).trans
    (Nat.card_le_card_of_injective (fun H => H.1) Subtype.val_injective)
