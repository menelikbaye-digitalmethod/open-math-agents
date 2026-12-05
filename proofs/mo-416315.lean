import OMAStatements.S_mo_416315

namespace MO416315Proof

open Classical

section

variable (n : ℕ) (α : ℕ → ℕ)

def S (n : ℕ) (α : ℕ → ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun i => α i ≠ 0)

def L (n : ℕ) (α : ℕ → ℕ) : ℕ :=
  (S n α).lcm id

lemma L_pos (n : ℕ) (α : ℕ → ℕ) : 0 < L n α := by
  rw [Nat.pos_iff_ne_zero]
  unfold L
  rw [Finset.lcm_ne_zero_iff]
  intro i hi
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hi
  dsimp [id]
  omega

lemma mem_S_pos {n : ℕ} {α : ℕ → ℕ} {i : ↥(S n α)} : 0 < i.1 := by
  have hi := i.2
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hi
  omega

lemma mem_S_alpha_pos {n : ℕ} {α : ℕ → ℕ} {i : ↥(S n α)} : 0 < α i.1 := by
  have hi := i.2
  simp only [S, Finset.mem_filter] at hi
  omega

lemma mem_S_dvd_L {n : ℕ} {α : ℕ → ℕ} (i : ↥(S n α)) : i.1 ∣ L n α :=
  Finset.dvd_lcm i.2

abbrev V (n : ℕ) (α : ℕ → ℕ) :=
  (i : ↥(S n α)) × (Fin (α i.1) × ZMod i.1)

instance (n : ℕ) (α : ℕ → ℕ) (i : ↥(S n α)) : NeZero i.1 :=
  ⟨(mem_S_pos (n := n) (α := α) (i := i)).ne'⟩

instance (n : ℕ) (α : ℕ → ℕ) : NeZero (L n α) :=
  ⟨(L_pos n α).ne'⟩

lemma card_V {n : ℕ} {α : ℕ → ℕ} (hsum : ∑ i ∈ Finset.Icc 1 n, i * α i = n) :
    Fintype.card (V n α) = n := by
  rw [Fintype.card_sigma]
  have h1 : (∑ i : ↥(S n α), Fintype.card (Fin (α i.1) × ZMod i.1)) =
      ∑ i ∈ S n α, i * α i := by
    rw [← Finset.sum_attach (S n α) (fun i => i * α i)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_comm]
  rw [h1]
  have h2 : ∑ i ∈ S n α, i * α i = ∑ i ∈ Finset.Icc 1 n, i * α i := by
    unfold S
    rw [Finset.sum_filter_of_ne]
    intro i _ hne h0
    apply hne
    simp [h0]
  exact h2.trans hsum

abbrev WParam (n : ℕ) (α : ℕ → ℕ) :=
  (i : ↥(S n α)) → Equiv.Perm (Fin (α i.1)) × (Fin (α i.1) → ZMod i.1)

def mkW {n : ℕ} {α : ℕ → ℕ} (p : WParam n α) : Equiv.Perm (V n α) where
  toFun x := ⟨x.1, (p x.1).1 x.2.1, x.2.2 + (p x.1).2 x.2.1⟩
  invFun x := ⟨x.1, (p x.1).1⁻¹ x.2.1, x.2.2 - (p x.1).2 ((p x.1).1⁻¹ x.2.1)⟩
  left_inv x := by
    rcases x with ⟨i, j, k⟩
    simp
  right_inv x := by
    rcases x with ⟨i, j, k⟩
    simp

lemma mkW_apply {n : ℕ} {α : ℕ → ℕ} (p : WParam n α) (i : ↥(S n α)) (j : Fin (α i.1))
    (k : ZMod i.1) :
    mkW p ⟨i, j, k⟩ = ⟨i, (p i).1 j, k + (p i).2 j⟩ :=
  rfl

lemma mkW_inj {n : ℕ} {α : ℕ → ℕ} : Function.Injective (mkW (n := n) (α := α)) := by
  intro p q hpq
  funext i
  apply Prod.ext
  · apply Equiv.ext
    intro j
    have h := congrArg (fun σ => σ ⟨i, j, 0⟩) hpq
    have h2 : (⟨(p i).1 j, (p i).2 j⟩ : Fin (α i.1) × ZMod i.1) = ⟨(q i).1 j, (q i).2 j⟩ := by
      simpa [mkW] using h
    exact congrArg Prod.fst h2
  · apply funext
    intro j
    have h := congrArg (fun σ => σ ⟨i, j, 0⟩) hpq
    have h2 : (⟨(p i).1 j, (p i).2 j⟩ : Fin (α i.1) × ZMod i.1) = ⟨(q i).1 j, (q i).2 j⟩ := by
      simpa [mkW] using h
    exact congrArg Prod.snd h2

lemma mkW_one {n : ℕ} {α : ℕ → ℕ} :
    mkW (n := n) (α := α) (fun _ => (1, 0)) = 1 := by
  apply Equiv.ext
  rintro ⟨i, j, k⟩
  simp [mkW]

lemma mkW_mul {n : ℕ} {α : ℕ → ℕ} (p q : WParam n α) :
    mkW p * mkW q = mkW (fun i => ((p i).1 * (q i).1, fun j => (q i).2 j + (p i).2 ((q i).1 j))) := by
  apply Equiv.ext
  rintro ⟨i, j, k⟩
  simp [mkW, add_assoc]

lemma mkW_inv {n : ℕ} {α : ℕ → ℕ} (p : WParam n α) :
    (mkW p)⁻¹ = mkW (fun i => ((p i).1⁻¹, fun j => - (p i).2 ((p i).1⁻¹ j))) := by
  apply inv_eq_of_mul_eq_one_left
  rw [mkW_mul]
  convert mkW_one using 2
  ext i
  · simp
  · simp

def W (n : ℕ) (α : ℕ → ℕ) : Subgroup (Equiv.Perm (V n α)) where
  carrier := Set.range (mkW (n := n) (α := α))
  mul_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨_, (mkW_mul p q).symm⟩
  one_mem' := ⟨_, mkW_one⟩
  inv_mem' := by
    rintro _ ⟨p, rfl⟩
    exact ⟨_, (mkW_inv p).symm⟩

lemma card_W (n : ℕ) (α : ℕ → ℕ) :
    Fintype.card (W n α) = ∏ i ∈ Finset.Icc 1 n, (i ^ α i * (α i).factorial) := by
  let ψ : WParam n α → W n α := fun p => ⟨mkW p, p, rfl⟩
  have hbij : Function.Bijective ψ :=
    ⟨fun p q h => mkW_inj (congrArg Subtype.val h), fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
  have hcard1 : Fintype.card (W n α) = Fintype.card (WParam n α) :=
    (Fintype.card_of_bijective hbij).symm
  rw [hcard1]
  have hcard2 : Fintype.card (WParam n α) = ∏ i : ↥(S n α), (i.1 ^ α i.1 * (α i.1).factorial) := by
    unfold WParam
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin, ZMod.card, mul_comm]
  rw [hcard2, Finset.prod_coe_sort (S n α) (fun i => i ^ α i * (α i).factorial)]
  symm
  unfold S
  rw [Finset.prod_filter_of_ne]
  intro i _ hne h0
  apply hne
  simp [h0]

def τ (n : ℕ) (α : ℕ → ℕ) (u : (ZMod (L n α))ˣ) : Equiv.Perm (V n α) where
  toFun x := ⟨x.1, x.2.1, ZMod.castHom (mem_S_dvd_L x.1) (ZMod x.1.1) (u : ZMod (L n α)) * x.2.2⟩
  invFun x := ⟨x.1, x.2.1, ZMod.castHom (mem_S_dvd_L x.1) (ZMod x.1.1) ((u⁻¹ : (ZMod (L n α))ˣ) : ZMod (L n α)) * x.2.2⟩
  left_inv x := by
    rcases x with ⟨i, j, k⟩
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
    dsimp only
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]
  right_inv x := by
    rcases x with ⟨i, j, k⟩
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
    dsimp only
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul]

lemma τ_apply (n : ℕ) (α : ℕ → ℕ) (u : (ZMod (L n α))ˣ) (i : ↥(S n α)) (j : Fin (α i.1))
    (k : ZMod i.1) :
    τ n α u ⟨i, j, k⟩ = ⟨i, j, ZMod.castHom (mem_S_dvd_L i) (ZMod i.1) (u : ZMod (L n α)) * k⟩ :=
  rfl

lemma τ_one (n : ℕ) (α : ℕ → ℕ) : τ n α 1 = 1 := by
  apply Equiv.ext
  rintro ⟨i, j, k⟩
  rw [τ_apply, Equiv.Perm.one_apply]
  refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
  rw [Units.val_one, map_one, one_mul]

lemma τ_mul (n : ℕ) (α : ℕ → ℕ) (u v : (ZMod (L n α))ˣ) :
    τ n α (u * v) = τ n α u * τ n α v := by
  apply Equiv.ext
  rintro ⟨i, j, k⟩
  rw [Equiv.Perm.mul_apply, τ_apply, τ_apply, τ_apply]
  refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
  rw [Units.val_mul, map_mul, mul_assoc]

lemma τ_conj_W (n : ℕ) (α : ℕ → ℕ) (u : (ZMod (L n α))ˣ) (p : WParam n α) :
    τ n α u * mkW p * (τ n α u)⁻¹ =
      mkW (fun i => ((p i).1, fun j =>
        ZMod.castHom (mem_S_dvd_L i) (ZMod i.1) (u : ZMod (L n α)) * (p i).2 j)) := by
  have hinv : (τ n α u)⁻¹ = τ n α u⁻¹ := by
    apply inv_eq_of_mul_eq_one_left
    rw [← τ_mul, inv_mul_cancel, τ_one]
  rw [hinv]
  apply Equiv.ext
  rintro ⟨i, j, k⟩
  have h1 : (τ n α u * mkW p * τ n α u⁻¹) ⟨i, j, k⟩ =
      ⟨i, (p i).1 j,
        ZMod.castHom (mem_S_dvd_L i) (ZMod i.1) (u : ZMod (L n α)) *
          (ZMod.castHom (mem_S_dvd_L i) (ZMod i.1) ((u⁻¹ : (ZMod (L n α))ˣ) : ZMod (L n α)) * k +
            (p i).2 j)⟩ := by
    change (τ n α u) ((mkW p) ((τ n α u⁻¹) ⟨i, j, k⟩)) = _
    rw [τ_apply, mkW_apply, τ_apply]
  have h2 : mkW (fun i => ((p i).1, fun j =>
        ZMod.castHom (mem_S_dvd_L i) (ZMod i.1) (u : ZMod (L n α)) * (p i).2 j)) ⟨i, j, k⟩ =
      ⟨i, (p i).1 j, k + ZMod.castHom (mem_S_dvd_L i) (ZMod i.1) (u : ZMod (L n α)) * (p i).2 j⟩ :=
    rfl
  rw [h1, h2]
  have hc : ZMod.castHom (mem_S_dvd_L i) (ZMod i.1) (u : ZMod (L n α)) *
      ZMod.castHom (mem_S_dvd_L i) (ZMod i.1) ((u⁻¹ : (ZMod (L n α))ˣ) : ZMod (L n α)) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hk : ZMod.castHom (mem_S_dvd_L i) (ZMod i.1) (u : ZMod (L n α)) *
      (ZMod.castHom (mem_S_dvd_L i) (ZMod i.1) ((u⁻¹ : (ZMod (L n α))ˣ) : ZMod (L n α)) * k +
        (p i).2 j) =
      k + ZMod.castHom (mem_S_dvd_L i) (ZMod i.1) (u : ZMod (L n α)) * (p i).2 j := by
    rw [mul_add, ← mul_assoc, hc, one_mul]
  rw [hk]

lemma τ_mem_W_imp (n : ℕ) (α : ℕ → ℕ) (u : (ZMod (L n α))ˣ) (h : τ n α u ∈ W n α) :
    u = 1 := by
  rcases h with ⟨p, hp⟩
  have hdiv : ∀ i ∈ S n α, (i : ℤ) ∣ ((ZMod.val (u : ZMod (L n α)) : ℤ) - 1) := by
    intro i hi
    have hα : 0 < α i := mem_S_alpha_pos (n := n) (α := α) (i := ⟨i, hi⟩)
    let j0 : Fin (α i) := ⟨0, hα⟩
    have h0 := congrArg (fun σ => σ ⟨⟨i, hi⟩, j0, 0⟩) hp
    have h0' : (p ⟨i, hi⟩).1 j0 = j0 ∧ (p ⟨i, hi⟩).2 j0 = (0 : ZMod i) := by
      simpa [τ, mkW] using h0
    have hcj : (p ⟨i, hi⟩).2 j0 = 0 := h0'.2
    have h1 := congrArg (fun σ => σ ⟨⟨i, hi⟩, j0, 1⟩) hp
    have h1' : (p ⟨i, hi⟩).1 j0 = j0 ∧
        1 + (p ⟨i, hi⟩).2 j0 = ZMod.castHom (mem_S_dvd_L ⟨i, hi⟩) (ZMod i) (u : ZMod (L n α)) := by
      simpa [τ, mkW] using h1
    have hcast : ZMod.castHom (mem_S_dvd_L ⟨i, hi⟩) (ZMod i) (u : ZMod (L n α)) = 1 := by
      simpa [hcj] using h1'.2.symm
    have hz : (((ZMod.val (u : ZMod (L n α)) : ℤ) - 1 : ℤ) : ZMod i) = 0 := by
      have hval : ((ZMod.val (u : ZMod (L n α)) : ℕ) : ZMod (L n α)) = (u : ZMod (L n α)) :=
        ZMod.natCast_zmod_val _
      rw [← hval, map_natCast] at hcast
      push_cast
      exact sub_eq_zero.mpr hcast
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ i).mp hz
  have hdvd_nat : L n α ∣ ((ZMod.val (u : ZMod (L n α)) : ℤ) - 1).natAbs := by
    unfold L
    apply Finset.lcm_dvd
    intro i hi
    dsimp [id]
    exact Int.natCast_dvd.mp (hdiv i hi)
  have hdvd_int : (L n α : ℤ) ∣ ((ZMod.val (u : ZMod (L n α)) : ℤ) - 1) :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd_nat)
  have hzL : (((ZMod.val (u : ZMod (L n α)) : ℤ) - 1 : ℤ) : ZMod (L n α)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (L n α)).mpr hdvd_int
  ext
  have hval : ((ZMod.val (u : ZMod (L n α)) : ℕ) : ZMod (L n α)) = (u : ZMod (L n α)) :=
    ZMod.natCast_zmod_val _
  push_cast at hzL
  have := sub_eq_zero.mp hzL
  simpa [hval] using this

def K (n : ℕ) (α : ℕ → ℕ) : Subgroup (Equiv.Perm (V n α)) where
  carrier := {σ | ∃ w ∈ W n α, ∃ u : (ZMod (L n α))ˣ, σ = w * τ n α u}
  mul_mem' := by
    rintro _ _ ⟨w₁, hw₁, u₁, rfl⟩ ⟨w₂, ⟨p₂, rfl⟩, u₂, rfl⟩
    refine ⟨w₁ * (τ n α u₁ * mkW p₂ * (τ n α u₁)⁻¹), ?_, u₁ * u₂, ?_⟩
    · refine Subgroup.mul_mem _ hw₁ ?_
      rw [τ_conj_W]
      exact ⟨_, rfl⟩
    · rw [τ_mul]
      group
  one_mem' := ⟨1, Subgroup.one_mem _, 1, by simp [τ_one]⟩
  inv_mem' := by
    rintro _ ⟨w, ⟨p, rfl⟩, u, rfl⟩
    refine ⟨τ n α u⁻¹ * (mkW p)⁻¹ * (τ n α u⁻¹)⁻¹, ?_, u⁻¹, ?_⟩
    · rcases mkW_inv p with hinv
      rw [hinv, τ_conj_W]
      exact ⟨_, rfl⟩
    · have h1 : (τ n α u)⁻¹ = τ n α u⁻¹ := by
        apply inv_eq_of_mul_eq_one_left
        rw [← τ_mul, inv_mul_cancel, τ_one]
      rw [mul_inv_rev, h1]
      group

lemma card_K (n : ℕ) (α : ℕ → ℕ) :
    Fintype.card (K n α) =
      Nat.totient (L n α) * ∏ i ∈ Finset.Icc 1 n, (i ^ α i * (α i).factorial) := by
  let φ : W n α × (ZMod (L n α))ˣ → K n α :=
    fun x => ⟨x.1.1 * τ n α x.2, x.1.1, x.1.2, x.2, rfl⟩
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨⟨w₁, hw₁⟩, u₁⟩ ⟨⟨w₂, hw₂⟩, u₂⟩ h
      have heq : w₁ * τ n α u₁ = w₂ * τ n α u₂ := congrArg Subtype.val h
      have hτ : τ n α (u₁ * u₂⁻¹) ∈ W n α := by
        have h1 : τ n α (u₁ * u₂⁻¹) = w₁⁻¹ * w₂ := by
          rw [τ_mul]
          have hinv : τ n α u₂⁻¹ = (τ n α u₂)⁻¹ := by
            apply eq_inv_of_mul_eq_one_left
            rw [← τ_mul, inv_mul_cancel, τ_one]
          rw [hinv]
          calc τ n α u₁ * (τ n α u₂)⁻¹ = w₁⁻¹ * (w₁ * τ n α u₁) * (τ n α u₂)⁻¹ := by group
            _ = w₁⁻¹ * (w₂ * τ n α u₂) * (τ n α u₂)⁻¹ := by rw [heq]
            _ = w₁⁻¹ * w₂ := by group
        rw [h1]
        exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hw₁) hw₂
      have hu : u₁ = u₂ := mul_inv_eq_one.mp (τ_mem_W_imp n α (u₁ * u₂⁻¹) hτ)
      subst hu
      have hw : w₁ = w₂ := mul_right_cancel heq
      subst hw
      rfl
    · rintro ⟨_, w, hw, u, rfl⟩
      exact ⟨⟨⟨w, hw⟩, u⟩, rfl⟩
  rw [← Fintype.card_of_bijective hbij, Fintype.card_prod, card_W, ZMod.card_units_eq_totient,
    mul_comm]

end

theorem main : ∀ (n : ℕ) (α : ℕ → ℕ), (∑ i ∈ Finset.Icc 1 n, i * α i = n) →
    (Nat.totient ((Finset.filter (fun i => α i ≠ 0) (Finset.Icc 1 n)).lcm id) *
      ∏ i ∈ Finset.Icc 1 n, (i ^ α i * (α i).factorial)) ∣ n.factorial := by
  intro n α hsum
  have hdvd := Subgroup.card_subgroup_dvd_card (K n α)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_K, Fintype.card_perm,
    card_V hsum] at hdvd
  exact hdvd

end MO416315Proof

theorem OMA.solution : type_of% @OMA.S_mo_416315.main := @MO416315Proof.main
