import OMAStatements.S_mo_511493

open OMA.S_mo_511493

/-! ### Part 1a: Weir's iterated wreath product $P_j \le S_{p^j}$ -/

private lemma padicValNat_pow_factorial (p : ℕ) [hp : Fact p.Prime] (j : ℕ) :
    padicValNat p (p ^ j).factorial = ∑ t ∈ Finset.range j, p ^ t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', padicValNat_factorial_mul, ih, Finset.sum_range_succ]

private lemma one_add_mul_sum_pow (p j : ℕ) :
    1 + p * (∑ t ∈ Finset.range j, p ^ t) = ∑ t ∈ Finset.range (j + 1), p ^ t := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, pow_succ', add_comm]

private lemma wreathPerm_apply (p j : ℕ) [NeZero p] (c : Fin p)
    (σ : Fin p → Equiv.Perm (Fin (p ^ j))) (q : Fin p) (r : Fin (p ^ j)) :
    wreathPerm p j c σ (finPowEquiv p j (q, r)) = finPowEquiv p j (q + c, σ q r) := by
  simp [wreathPerm]

private noncomputable def weirSylowSuccEquiv (p : ℕ) [hp : Fact p.Prime] [NeZero p] (j : ℕ) :
    Fin p × (Fin p → weirSylow p j) ≃ weirSylow p (j + 1) :=
  Equiv.ofBijective
    (fun pair => ⟨wreathPerm p j pair.1 (fun q => (pair.2 q).1),
      ⟨pair.1, fun q => (pair.2 q).1, fun q => (pair.2 q).2, rfl⟩⟩)
    ⟨by
      rintro ⟨c₁, σ₁⟩ ⟨c₂, σ₂⟩ h
      have hperm : wreathPerm p j c₁ (fun q => (σ₁ q).1) =
          wreathPerm p j c₂ (fun q => (σ₂ q).1) := congrArg Subtype.val h
      have h0 : Fin (p ^ j) := ⟨0, pow_pos hp.out.pos j⟩
      have hq0 : Fin p := ⟨0, hp.out.pos⟩
      have hev : ∀ q r, (q + c₁, (σ₁ q).1 r) = (q + c₂, (σ₂ q).1 r) := by
        intro q r
        have := congrArg (fun τ => τ (finPowEquiv p j (q, r))) hperm
        rw [wreathPerm_apply, wreathPerm_apply] at this
        exact (finPowEquiv p j).injective this
      have hc : c₁ = c₂ := by
        have := congrArg Prod.fst (hev hq0 h0)
        exact add_left_cancel this
      have hσ : σ₁ = σ₂ := by
        funext q
        apply Subtype.ext
        ext r
        have := congrArg Prod.snd (hev q r)
        exact congrArg Fin.val this
      exact Prod.ext hc hσ,
     by
      rintro ⟨τ, c, σ, hσ, rfl⟩
      exact ⟨⟨c, fun q => ⟨σ q, hσ q⟩⟩, rfl⟩⟩

private lemma weirSylow_card (p : ℕ) [hp : Fact p.Prime] [NeZero p] (j : ℕ) :
    Nat.card (weirSylow p j) = p ^ padicValNat p (p ^ j).factorial := by
  rw [padicValNat_pow_factorial]
  induction j with
  | zero =>
    simp only [weirSylow, Finset.range_zero, Finset.sum_empty, pow_zero]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩
  | succ j ih =>
    rw [← Nat.card_congr (weirSylowSuccEquiv p j), Nat.card_prod, Nat.card_fun,
      Nat.card_eq_fintype_card, Fintype.card_fin, ih, ← pow_mul, mul_comm (∑ t ∈ Finset.range j, p ^ t),
      ← pow_succ', add_comm _ 1, one_add_mul_sum_pow]

private lemma weirSylow_pretransitive (p : ℕ) [Fact p.Prime] [NeZero p] (j : ℕ) :
    MulAction.IsPretransitive (weirSylow p j) (Fin (p ^ j)) := by
  induction j with
  | zero =>
    refine ⟨fun x y => ⟨1, ?_⟩⟩
    change x = y
    have hx : x.1 < 1 := by simpa using x.isLt
    have hy : y.1 < 1 := by simpa using y.isLt
    exact Fin.ext (by omega)
  | succ j ih =>
    refine ⟨fun x y => ?_⟩
    obtain ⟨⟨q₁, r₁⟩, rfl⟩ := (finPowEquiv p j).surjective x
    obtain ⟨⟨q₂, r₂⟩, rfl⟩ := (finPowEquiv p j).surjective y
    obtain ⟨τ, hτ⟩ := ih.exists_smul_eq r₁ r₂
    refine ⟨⟨wreathPerm p j (q₂ - q₁) (fun _ => τ.1),
      ⟨q₂ - q₁, fun _ => τ.1, fun _ => τ.2, rfl⟩⟩, ?_⟩
    change wreathPerm p j (q₂ - q₁) (fun _ => τ.1) (finPowEquiv p j (q₁, r₁)) =
      finPowEquiv p j (q₂, r₂)
    rw [wreathPerm_apply]
    have hτ' : τ.1 r₁ = r₂ := hτ
    simp [hτ']

private lemma weirSylow_orbit_dvd (p : ℕ) [hp : Fact p.Prime] [NeZero p] (j : ℕ)
    (α : Type) (w : Fin (p ^ j) → α) (hnc : ∃ x y, w x ≠ w y) :
    p ∣ Nat.card {u : Fin (p ^ j) → α | ∃ σ : weirSylow p j, u = w ∘ σ.1} := by
  let _ : MulAction (weirSylow p j) (Fin (p ^ j) → α) :=
    { smul := fun σ u r => u ((σ.1⁻¹ : Equiv.Perm (Fin (p ^ j))) r)
      one_smul := fun u => by
        ext r; change u ((1 : Equiv.Perm (Fin (p ^ j)))⁻¹ r) = u r; simp
      mul_smul := fun σ₁ σ₂ u => by
        ext r; change u ((σ₁.1 * σ₂.1)⁻¹ r) = u (σ₂.1⁻¹ (σ₁.1⁻¹ r))
        simp [mul_inv_rev, Equiv.Perm.mul_apply] }
  have horb_eq : {u : Fin (p ^ j) → α | ∃ σ : weirSylow p j, u = w ∘ σ.1} =
      (MulAction.orbit (weirSylow p j) w : Set (Fin (p ^ j) → α)) := by
    ext u
    simp only [Set.mem_ofPred_eq, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨σ, rfl⟩
      refine ⟨σ⁻¹, ?_⟩
      ext r
      show w (((σ⁻¹).1⁻¹ : Equiv.Perm (Fin (p ^ j))) r) = w (σ.1 r)
      simp
    · rintro ⟨σ, rfl⟩
      refine ⟨σ⁻¹, ?_⟩
      ext r
      show w ((σ.1⁻¹ : Equiv.Perm (Fin (p ^ j))) r) = w ((σ⁻¹).1 r)
      rfl
  rw [horb_eq]
  have hdvd : Nat.card (MulAction.orbit (weirSylow p j) w) ∣ Nat.card (weirSylow p j) := by
    have heq := MulAction.orbitEquivQuotientStabilizer (weirSylow p j) w
    rw [Nat.card_congr heq]
    have hlag := Subgroup.card_mul_index (MulAction.stabilizer (weirSylow p j) w)
    exact ⟨Nat.card (MulAction.stabilizer (weirSylow p j) w), by
      rw [mul_comm]; exact hlag.symm⟩
  rw [weirSylow_card] at hdvd
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
  cases m with
  | zero =>
    exfalso
    rw [pow_zero] at hm
    obtain ⟨x, y, hxy⟩ := hnc
    obtain ⟨σ, hσ⟩ := (weirSylow_pretransitive p j).exists_smul_eq x y
    have hsub : Subsingleton (MulAction.orbit (weirSylow p j) w) :=
      (Nat.card_eq_one_iff_unique.mp hm).1
    have hw_eq : (⟨σ⁻¹ • w, ⟨σ⁻¹, rfl⟩⟩ : MulAction.orbit (weirSylow p j) w) =
        ⟨w, MulAction.mem_orbit_self w⟩ := Subsingleton.elim _ _
    have hfun : σ⁻¹ • w = w := congrArg Subtype.val hw_eq
    have hval := congrFun hfun x
    have hσ' : σ.1 x = y := hσ
    have hval' : w (((σ⁻¹).1⁻¹ : Equiv.Perm (Fin (p ^ j))) x) = w x := hval
    simp only [Subgroup.coe_inv, inv_inv, hσ'] at hval'
    exact hxy hval'.symm
  | succ m =>
    rw [hm, pow_succ]
    exact dvd_mul_left p _

private lemma part_1a :
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (j : ℕ),
      Nat.card (weirSylow p j) = p ^ padicValNat p (p ^ j).factorial ∧
      MulAction.IsPretransitive (weirSylow p j) (Fin (p ^ j)) ∧
      ∀ (α : Type) (w : Fin (p ^ j) → α), (∃ x y, w x ≠ w y) →
        p ∣ Nat.card {u : Fin (p ^ j) → α | ∃ σ : weirSylow p j, u = w ∘ σ.1} :=
  fun p _ _ j => ⟨weirSylow_card p j, weirSylow_pretransitive p j, weirSylow_orbit_dvd p j⟩

/-! ### Part 1b: Weir's block-product Sylow $p$-subgroup $P_n \le S_n$ -/

private lemma padicValNat_basePVal (p : ℕ) [hp : Fact p.Prime] :
    ∀ (k : ℕ) (a : Fin (k + 1) → ℕ), (∀ i, a i < p) →
      padicValNat p (basePVal p k a).factorial =
        ∑ i : Fin (k + 1), a i * padicValNat p (p ^ (i : ℕ)).factorial := by
  intro k
  induction k with
  | zero =>
    intro a ha
    have h0 : basePVal p 0 a = a 0 := by simp [basePVal]
    rw [h0]
    have hlt := ha 0
    have hlhs : padicValNat p (a 0).factorial = 0 := by
      have := padicValNat_factorial_mul_add (p := p) 0 hlt
      simpa using this
    simp [hlhs]
  | succ k ih =>
    intro a ha
    let a' : Fin (k + 1) → ℕ := fun i => a i.succ
    have ha' : ∀ i, a' i < p := fun i => ha i.succ
    have hbase : basePVal p (k + 1) a = p * basePVal p k a' + a 0 := by
      unfold basePVal
      rw [Fin.sum_univ_succ (f := fun i : Fin (k + 2) => a i * p ^ (i : ℕ)),
        Fin.val_zero, pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [a']
      rw [Fin.val_succ, pow_succ']
      ring
    rw [hbase, padicValNat_factorial_mul_add _ (ha 0), padicValNat_factorial_mul, ih a' ha']
    rw [Fin.sum_univ_succ (f := fun i : Fin (k + 2) => a i * padicValNat p (p ^ (i : ℕ)).factorial)]
    simp only [Fin.val_zero, pow_zero, Nat.factorial_one, padicValNat_one_right, mul_zero, zero_add]
    unfold basePVal
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [a']
    rw [Fin.val_succ, pow_succ', padicValNat_factorial_mul, mul_add]

private noncomputable def weirSylowNMulEquiv (p k : ℕ) [NeZero p] (a : Fin (k + 1) → ℕ) :
    (∀ i : Fin (k + 1), Fin (a i) → weirSylow p (i : ℕ)) ≃* weirSylowN p k a :=
  MulEquiv.ofBijective
    ({ toFun := fun f =>
        ⟨(blockEquiv p k a).permCongr (blockPerm p k a (fun i r => (f i r).1)),
          ⟨fun i r => (f i r).1, fun i r => (f i r).2, rfl⟩⟩
       map_one' := by
        apply Subtype.ext
        refine Equiv.ext fun x => ?_
        obtain ⟨y, rfl⟩ := (blockEquiv p k a).surjective x
        simp [blockPerm]
       map_mul' := fun f₁ f₂ => by
        apply Subtype.ext
        refine Equiv.ext fun x => ?_
        obtain ⟨y, rfl⟩ := (blockEquiv p k a).surjective x
        simp [blockPerm] } :
      (∀ i : Fin (k + 1), Fin (a i) → weirSylow p (i : ℕ)) →* weirSylowN p k a)
    ⟨by
      intro f₁ f₂ h
      have hperm : (blockEquiv p k a).permCongr (blockPerm p k a (fun i r => (f₁ i r).1)) =
          (blockEquiv p k a).permCongr (blockPerm p k a (fun i r => (f₂ i r).1)) :=
        congrArg Subtype.val h
      funext i r
      apply Subtype.ext
      refine Equiv.ext fun s => ?_
      have hev := congrArg (fun τ => τ (blockEquiv p k a ⟨i, r, s⟩)) hperm
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hev
      have hblk := (blockEquiv p k a).injective hev
      simp only [blockPerm, Equiv.coe_fn_mk, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq,
        true_and] at hblk
      exact hblk,
     by
      rintro ⟨τ, σ, hσ, rfl⟩
      exact ⟨fun i r => ⟨σ i r, hσ i r⟩, rfl⟩⟩

private lemma part_1b :
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k : ℕ) (a : Fin (k + 1) → ℕ),
      (∀ i, a i < p) →
      Nat.card (weirSylowN p k a) = p ^ padicValNat p (basePVal p k a).factorial ∧
      Nonempty (weirSylowN p k a ≃* ∀ i : Fin (k + 1), Fin (a i) → weirSylow p i) := by
  intro p _ _ k a ha
  refine ⟨?_, ⟨(weirSylowNMulEquiv p k a).symm⟩⟩
  rw [← Nat.card_congr (weirSylowNMulEquiv p k a).toEquiv, Nat.card_pi, padicValNat_basePVal p k a ha]
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin (a i)), Fintype.card_fin,
    weirSylow_card, ← pow_mul, mul_comm]

/-! ### Part 2: Frobenius twist via Weir Sylow coinvariants -/

private lemma mk_permAct_eq {K : Type*} [CommRing K] {m : ℕ}
    {H : Subgroup (Equiv.Perm (Fin m))} (σ : H) (f : TensorPow K m) :
    (Submodule.Quotient.mk (permAct σ.1 f) : Coinv K m H) = Submodule.Quotient.mk f :=
  (Submodule.Quotient.eq (coinvRel K m H)).mpr (Submodule.subset_span ⟨σ, f, rfl⟩)

private lemma permAct_pureTensor_comp {K : Type*} [CommRing K] {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (v : Fin m → (Fin 2 → K)) :
    permAct σ (pureTensor (v ∘ σ)) = pureTensor v := by
  ext w
  dsimp only [permAct, pureTensor, Function.comp_apply]
  exact Fintype.prod_equiv σ _ _ fun r => rfl

private lemma pureTensor_add {K : Type*} [CommRing K] {m : ℕ} (v w : Fin 2 → K) :
    pureTensor (fun _ : Fin m => v + w) =
      ∑ c : Fin m → Bool, pureTensor (fun r => if c r then v else w) := by
  ext u
  dsimp only [pureTensor]
  rw [Finset.sum_apply]
  have hterm : ∀ r : Fin m, (v + w) (u r) = ∑ b : Bool, (if b then v (u r) else w (u r)) := by
    intro r; simp
  simp_rw [hterm]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  dsimp only [pureTensor]
  refine Finset.prod_congr rfl fun r _ => ?_
  cases c r <;> rfl

private lemma slAct_pureTensor {K : Type*} [CommRing K] {m : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (v : Fin m → (Fin 2 → K)) :
    slAct g (pureTensor v) = pureTensor (fun r => g.1.mulVec (v r)) := by
  ext w
  dsimp only [slAct, LinearMap.coe_mk, AddHom.coe_mk, pureTensor, Matrix.mulVec, dotProduct]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.prod_mul_distrib]

private lemma part_2 :
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (K : Type) [CommRing K] [CharP K p] (i : ℕ),
      (∀ v w : Fin 2 → K, diagCoinv K p i (v + w) = diagCoinv K p i v + diagCoinv K p i w) ∧
      (∀ (c : K) (v : Fin 2 → K), diagCoinv K p i (c • v) = (c ^ (p ^ i)) • diagCoinv K p i v) ∧
      (∀ (g : Matrix.SpecialLinearGroup (Fin 2) K) (v : Fin 2 → K),
        diagCoinv K p i (g.1.mulVec v) = coinvSlAct g (diagCoinv K p i v)) := by
  intro p hp _ K _ _ i
  refine ⟨?_, ?_, ?_⟩
  · -- Additivity via non-constant orbit divisibility by p
    intro v w
    unfold diagCoinv
    rw [pureTensor_add]
    change (Submodule.mkQ (coinvRel K (p ^ i) (weirSylow p i)))
        (∑ c : Fin (p ^ i) → Bool, pureTensor (fun r => if c r then v else w)) =
      Submodule.Quotient.mk (pureTensor (fun _ => v)) +
        Submodule.Quotient.mk (pureTensor (fun _ => w))
    rw [map_sum]
    let cTrue : Fin (p ^ i) → Bool := fun _ => true
    let cFalse : Fin (p ^ i) → Bool := fun _ => false
    have hne_tf : cTrue ≠ cFalse := by
      intro h
      have := congrFun h ⟨0, pow_pos hp.out.pos i⟩
      simp [cTrue, cFalse] at this
    let S : Finset (Fin (p ^ i) → Bool) := Finset.univ.filter (fun c => ∃ x y, c x ≠ c y)
    have hsplit : (Finset.univ : Finset (Fin (p ^ i) → Bool)) =
        insert cTrue (insert cFalse S) := by
      ext c
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff, S]
      by_cases ht : c = cTrue
      · exact Or.inl ht
      · by_cases hf : c = cFalse
        · exact Or.inr (Or.inl hf)
        · right; right
          have h1 : ∃ x, c x = false := by
            by_contra hall
            push Not at hall
            apply ht; funext x
            cases hx : c x
            · exact False.elim (hall x hx)
            · rfl
          have h2 : ∃ y, c y = true := by
            by_contra hall
            push Not at hall
            apply hf; funext y
            cases hy : c y
            · rfl
            · exact False.elim (hall y hy)
          obtain ⟨x, hx⟩ := h1
          obtain ⟨y, hy⟩ := h2
          exact ⟨x, y, by simp [hx, hy]⟩
    have ht_not : cTrue ∉ insert cFalse S := by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, S]
      rintro (h | ⟨x, y, hxy⟩)
      · exact hne_tf h
      · exact hxy rfl
    have hf_not : cFalse ∉ S := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      rintro ⟨x, y, hxy⟩
      exact hxy rfl
    rw [hsplit, Finset.sum_insert ht_not, Finset.sum_insert hf_not]
    have hterm_t : (Submodule.mkQ (coinvRel K (p ^ i) (weirSylow p i)))
        (pureTensor (fun r => if cTrue r then v else w)) =
        Submodule.Quotient.mk (pureTensor (fun _ => v)) := rfl
    have hterm_f : (Submodule.mkQ (coinvRel K (p ^ i) (weirSylow p i)))
        (pureTensor (fun r => if cFalse r then v else w)) =
        Submodule.Quotient.mk (pureTensor (fun _ => w)) := rfl
    rw [hterm_t, hterm_f, ← add_assoc]
    suffices hS_zero : ∑ c ∈ S,
        (Submodule.mkQ (coinvRel K (p ^ i) (weirSylow p i)))
          (pureTensor (fun r => if c r then v else w)) = 0 by
      rw [hS_zero, add_zero]
    let _ : MulAction (weirSylow p i) (Fin (p ^ i) → Bool) :=
      { smul := fun σ c r => c ((σ.1⁻¹ : Equiv.Perm (Fin (p ^ i))) r)
        one_smul := fun c => by
          ext r; change c ((1 : Equiv.Perm (Fin (p ^ i)))⁻¹ r) = c r; simp
        mul_smul := fun σ₁ σ₂ c => by
          ext r; change c ((σ₁.1 * σ₂.1)⁻¹ r) = c (σ₂.1⁻¹ (σ₁.1⁻¹ r))
          simp [mul_inv_rev, Equiv.Perm.mul_apply] }
    classical
    let q : (Fin (p ^ i) → Bool) → Quotient (MulAction.orbitRel (weirSylow p i) (Fin (p ^ i) → Bool)) :=
      Quotient.mk (MulAction.orbitRel (weirSylow p i) (Fin (p ^ i) → Bool))
    rw [← Finset.sum_fiberwise_of_maps_to (g := q) (t := S.image q)
      (fun c hc => Finset.mem_image_of_mem q hc)]
    refine Finset.sum_eq_zero fun orb horb => ?_
    obtain ⟨c₀, hc₀S, rfl⟩ := Finset.mem_image.mp horb
    have hnc : ∃ x y, c₀ x ≠ c₀ y := (Finset.mem_filter.mp hc₀S).2
    have hconst : ∀ c ∈ S.filter (fun c => q c = q c₀),
        (Submodule.mkQ (coinvRel K (p ^ i) (weirSylow p i)))
          (pureTensor (fun r => if c r then v else w)) =
          Submodule.Quotient.mk (pureTensor (fun r => if c₀ r then v else w)) := by
      intro c hc
      have hq : q c = q c₀ := (Finset.mem_filter.mp hc).2
      have hrel : c ∈ MulAction.orbit (weirSylow p i) c₀ := Quotient.exact hq
      obtain ⟨σ, hσ⟩ := hrel
      let τ : weirSylow p i := σ⁻¹
      have hc_eq : (fun r => if c r then v else w) = (fun r => if c₀ r then v else w) ∘ τ.1 := by
        ext r j
        have hcr : c r = c₀ ((σ.1⁻¹ : Equiv.Perm (Fin (p ^ i))) r) := by
          rw [← hσ]; rfl
        rw [hcr]
        rfl
      have hpt : permAct τ.1 (pureTensor (fun r => if c r then v else w)) =
          pureTensor (fun r => if c₀ r then v else w) := by
        rw [hc_eq, permAct_pureTensor_comp]
      change (Submodule.Quotient.mk (pureTensor (fun r => if c r then v else w)) :
          Coinv K (p ^ i) (weirSylow p i)) = _
      rw [← mk_permAct_eq τ, hpt]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const]
    have hcard_eq : (S.filter (fun c => q c = q c₀)).card =
        Nat.card {u : Fin (p ^ i) → Bool | ∃ σ : weirSylow p i, u = c₀ ∘ σ.1} := by
      have hset : (S.filter (fun c => q c = q c₀) : Set (Fin (p ^ i) → Bool)) =
          {u : Fin (p ^ i) → Bool | ∃ σ : weirSylow p i, u = c₀ ∘ σ.1} := by
        ext c
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, S, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, hq⟩
          obtain ⟨σ, hσ⟩ := Quotient.exact hq
          exact ⟨σ⁻¹, hσ.symm⟩
        · rintro ⟨σ, rfl⟩
          refine ⟨?_, Quotient.sound ⟨σ⁻¹, ?_⟩⟩
          · obtain ⟨x, y, hxy⟩ := hnc
            exact ⟨σ.1⁻¹ x, σ.1⁻¹ y, by simpa using hxy⟩
          · ext r
            show c₀ (((σ⁻¹).1⁻¹ : Equiv.Perm (Fin (p ^ i))) r) = c₀ (σ.1 r)
            simp
      rw [← hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hdvd : p ∣ (S.filter (fun c => q c = q c₀)).card := by
      rw [hcard_eq]
      exact weirSylow_orbit_dvd p i Bool c₀ hnc
    rw [← Nat.cast_smul_eq_nsmul K, (CharP.cast_eq_zero_iff K p _).mpr hdvd, zero_smul]
  · -- Frobenius scalar semilinearity
    intro c v
    unfold diagCoinv
    have hsmul : pureTensor (fun _ : Fin (p ^ i) => c • v) =
        (c ^ (p ^ i)) • pureTensor (fun _ : Fin (p ^ i) => v) := by
      ext w
      simp [pureTensor, Finset.prod_mul_distrib]
    rw [hsmul]
    exact (Submodule.mkQ (coinvRel K (p ^ i) (weirSylow p i))).map_smul _ _
  · -- SL_2(K)-equivariance
    intro g v
    unfold diagCoinv coinvSlAct
    rw [Submodule.mapQ_apply, slAct_pureTensor]

/-! ### Part 3: Steinberg tensor product factorization through Weir's Sylow coinvariants -/

private lemma symMap_pureTensor {K : Type*} [CommRing K] {m : ℕ}
    (v : Fin m → (Fin 2 → K)) :
    symMap K m (pureTensor v) =
      ∏ r : Fin m, (v r 0 • MvPolynomial.X 0 + v r 1 • MvPolynomial.X 1) := by
  dsimp only [symMap, LinearMap.coe_mk, AddHom.coe_mk, pureTensor]
  have hsum : ∀ r : Fin m,
      v r 0 • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) + v r 1 • MvPolynomial.X 1 =
        ∑ j : Fin 2, v r j • (MvPolynomial.X j : MvPolynomial (Fin 2) K) := by
    intro r; rw [Fin.sum_univ_two]
  simp_rw [hsum]
  rw [Fintype.prod_sum (fun (r : Fin m) (j : Fin 2) => v r j • (MvPolynomial.X j : MvPolynomial (Fin 2) K))]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Algebra.smul_def, Finset.prod_mul_distrib, map_prod]

private lemma baseP_digits_injective (p : ℕ) (hp : 1 < p) :
    ∀ (k : ℕ) (d₁ d₂ : Fin (k + 1) → ℕ),
      (∀ i, d₁ i < p) → (∀ i, d₂ i < p) →
      (∑ i : Fin (k + 1), d₁ i * p ^ (i : ℕ)) = ∑ i : Fin (k + 1), d₂ i * p ^ (i : ℕ) →
      d₁ = d₂ := by
  intro k
  induction k with
  | zero =>
    intro d₁ d₂ _ _ h
    funext i
    fin_cases i
    simpa using h
  | succ k ih =>
    intro d₁ d₂ h₁ h₂ h
    have hsplit : ∀ d : Fin (k + 2) → ℕ,
        ∑ i : Fin (k + 2), d i * p ^ (i : ℕ) =
          d 0 + p * ∑ i : Fin (k + 1), d i.succ * p ^ (i : ℕ) := by
      intro d
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, pow_succ']
      ring
    rw [hsplit d₁, hsplit d₂] at h
    have h0 : d₁ 0 = d₂ 0 := by
      have hmod := congrArg (· % p) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h₁ 0),
        Nat.mod_eq_of_lt (h₂ 0)] at hmod
      exact hmod
    have hdiv : ∑ i : Fin (k + 1), d₁ i.succ * p ^ (i : ℕ) =
        ∑ i : Fin (k + 1), d₂ i.succ * p ^ (i : ℕ) := by
      have hp0 : 0 < p := by omega
      have hsub : p * ∑ i : Fin (k + 1), d₁ i.succ * p ^ (i : ℕ) =
          p * ∑ i : Fin (k + 1), d₂ i.succ * p ^ (i : ℕ) := by omega
      exact Nat.eq_of_mul_eq_mul_left hp0 hsub
    have htail := ih (fun i => d₁ i.succ) (fun i => d₂ i.succ)
      (fun i => h₁ i.succ) (fun i => h₂ i.succ) hdiv
    funext i
    refine Fin.cases h0 (fun j => congrFun htail j) i

private lemma steinbergBasisPoly_eq_monomial (p k : ℕ) (a : Fin (k + 1) → ℕ)
    (K : Type*) [CommRing K] (e : (i : Fin (k + 1)) → Fin (a i + 1)) :
    steinbergBasisPoly p k a K e =
      MvPolynomial.monomial
        (Finsupp.single (0 : Fin 2) (∑ i : Fin (k + 1), (e i : ℕ) * p ^ (i : ℕ)) +
          Finsupp.single (1 : Fin 2) (∑ i : Fin (k + 1), (a i - (e i : ℕ)) * p ^ (i : ℕ))) 1 := by
  unfold steinbergBasisPoly
  have hterm : ∀ i : Fin (k + 1),
      (MvPolynomial.X (0 : Fin 2) ^ (p ^ (i : ℕ)) : MvPolynomial (Fin 2) K) ^ (e i : ℕ) *
        (MvPolynomial.X (1 : Fin 2) ^ (p ^ (i : ℕ)) : MvPolynomial (Fin 2) K) ^ (a i - (e i : ℕ)) =
        MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) ((e i : ℕ) * p ^ (i : ℕ)) +
            Finsupp.single (1 : Fin 2) ((a i - (e i : ℕ)) * p ^ (i : ℕ))) 1 := by
    intro i
    rw [← pow_mul, ← pow_mul, mul_comm (p ^ (i : ℕ)), mul_comm (p ^ (i : ℕ))]
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
  simp_rw [hterm]
  have hprod : ∀ (s : Finset (Fin (k + 1))) (f : Fin (k + 1) → (Fin 2 →₀ ℕ)),
      ∏ i ∈ s, (MvPolynomial.monomial (f i) (1 : K)) =
        MvPolynomial.monomial (∑ i ∈ s, f i) (1 : K) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, MvPolynomial.monomial_mul, mul_one]
  rw [hprod, Finset.sum_add_distrib]
  refine congrArg (fun d => MvPolynomial.monomial d (1 : K)) ?_
  ext j
  fin_cases j <;> simp

private lemma linear_comb_binary_pow {R : Type*} [CommRing R] {K : Type*} [CommRing K]
    [Algebra K R] (A B : R) (α β : K) (m : ℕ) :
    ∃ c : Fin (m + 1) → K,
      (α • A + β • B) ^ m = ∑ r : Fin (m + 1), c r • (A ^ (r : ℕ) * B ^ (m - (r : ℕ))) := by
  induction m with
  | zero =>
    exact ⟨fun _ => 1, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    rw [pow_succ, hc, mul_add, Finset.sum_mul, Finset.sum_mul]
    let c₁ : Fin (m + 2) → K := fun r =>
      if h : (r : ℕ) = 0 then 0 else c ⟨(r : ℕ) - 1, by omega⟩ * α
    let c₂ : Fin (m + 2) → K := fun r =>
      if h : (r : ℕ) < m + 1 then c ⟨r, h⟩ * β else 0
    refine ⟨fun r => c₁ r + c₂ r, ?_⟩
    simp_rw [add_smul, Finset.sum_add_distrib]
    congr 1
    · symm
      rw [Fin.sum_univ_succ]
      simp only [c₁, Fin.val_zero, ↓reduceDIte, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
      rw [smul_mul_smul_comm, mul_right_comm (A ^ (r : ℕ)), ← pow_succ, Nat.add_sub_add_right]
    · symm
      rw [Fin.sum_univ_castSucc]
      simp only [c₂, Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Fin.val_castSucc, r.isLt, ↓reduceDIte, Fin.eta]
      rw [smul_mul_smul_comm, mul_assoc (A ^ (r : ℕ)), ← pow_succ]
      have hr : (r : ℕ) ≤ m := Nat.lt_succ_iff.mp r.isLt
      have hexp : m + 1 - (r : ℕ) = m - (r : ℕ) + 1 := by omega
      rw [hexp]

private lemma linear_comb_binary_mul {R : Type*} [CommRing R] {K : Type*} [CommRing K]
    [Algebra K R] (A B : R) {m₁ m₂ : ℕ}
    (c₁ : Fin (m₁ + 1) → K) (c₂ : Fin (m₂ + 1) → K) :
    ∃ c : Fin (m₁ + m₂ + 1) → K,
      (∑ r : Fin (m₁ + 1), c₁ r • (A ^ (r : ℕ) * B ^ (m₁ - (r : ℕ)))) *
        (∑ s : Fin (m₂ + 1), c₂ s • (A ^ (s : ℕ) * B ^ (m₂ - (s : ℕ)))) =
        ∑ t : Fin (m₁ + m₂ + 1), c t • (A ^ (t : ℕ) * B ^ (m₁ + m₂ - (t : ℕ))) := by
  classical
  let c : Fin (m₁ + m₂ + 1) → K := fun t =>
    ∑ r : Fin (m₁ + 1), ∑ s : Fin (m₂ + 1),
      if (r : ℕ) + (s : ℕ) = (t : ℕ) then c₁ r * c₂ s else 0
  refine ⟨c, ?_⟩
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]
  have hterm : ∀ (r : Fin (m₁ + 1)) (s : Fin (m₂ + 1)),
      (c₁ r * c₂ s) • ((A ^ (r : ℕ) * B ^ (m₁ - (r : ℕ))) * (A ^ (s : ℕ) * B ^ (m₂ - (s : ℕ)))) =
        ∑ t : Fin (m₁ + m₂ + 1),
          (if (r : ℕ) + (s : ℕ) = (t : ℕ) then c₁ r * c₂ s else 0) •
            (A ^ (t : ℕ) * B ^ (m₁ + m₂ - (t : ℕ))) := by
    intro r s
    let t₀ : Fin (m₁ + m₂ + 1) := ⟨(r : ℕ) + (s : ℕ), by omega⟩
    rw [Finset.sum_eq_single t₀]
    · simp only [t₀, ↓reduceIte]
      congr 1
      have hr : (r : ℕ) ≤ m₁ := Nat.lt_succ_iff.mp r.isLt
      have hs : (s : ℕ) ≤ m₂ := Nat.lt_succ_iff.mp s.isLt
      have hexp : m₁ - (r : ℕ) + (m₂ - (s : ℕ)) = m₁ + m₂ - ((r : ℕ) + (s : ℕ)) := by omega
      calc (A ^ (r : ℕ) * B ^ (m₁ - (r : ℕ))) * (A ^ (s : ℕ) * B ^ (m₂ - (s : ℕ)))
          = (A ^ (r : ℕ) * A ^ (s : ℕ)) * (B ^ (m₁ - (r : ℕ)) * B ^ (m₂ - (s : ℕ))) := by ring
        _ = A ^ ((r : ℕ) + (s : ℕ)) * B ^ (m₁ + m₂ - ((r : ℕ) + (s : ℕ))) := by
              rw [← pow_add, ← pow_add, hexp]
    · intro t _ ht
      have hne : (r : ℕ) + (s : ℕ) ≠ (t : ℕ) := fun h => ht (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ t₀) h
  simp_rw [hterm]
  conv_lhs =>
    arg 2; ext r
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only [c]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_smul]

private lemma part_3 :
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (K : Type) [Field K] [CharP K p]
      (k : ℕ) (a : Fin (k + 1) → ℕ), (∀ i, a i < p) →
      (∃ lift : SteinbergSpace k a K →ₗ[K] Coinv K (basePVal p k a) (weirSylowN p k a),
        (coinvSymMap K (basePVal p k a) (weirSylowN p k a)).comp lift = steinbergMap p k a K) ∧
      Function.Injective (steinbergMap p k a K) ∧
      (∀ (g : Matrix.SpecialLinearGroup (Fin 2) K) (x : MvPolynomial (Fin 2) K),
        x ∈ LinearMap.range (steinbergMap p k a K) →
        slPolyAct g x ∈ LinearMap.range (steinbergMap p k a K)) ∧
      Module.finrank K (LinearMap.range (steinbergMap p k a K)) =
        ∏ i : Fin (k + 1), (a i + 1) := by
  intro p hp _ K _ _ k a ha
  -- 1. Factorization through Weir's Sylow coinvariants
  have hlift : ∃ lift : SteinbergSpace k a K →ₗ[K] Coinv K (basePVal p k a) (weirSylowN p k a),
      (coinvSymMap K (basePVal p k a) (weirSylowN p k a)).comp lift = steinbergMap p k a K := by
    let basisVec : ((i : Fin (k + 1)) → Fin (a i + 1)) → Fin (basePVal p k a) → (Fin 2 → K) :=
      fun e t =>
        let y := (blockEquiv p k a).symm t
        if (y.2.1 : ℕ) < (e y.1 : ℕ) then ![1, 0] else ![0, 1]
    let lift : SteinbergSpace k a K →ₗ[K] Coinv K (basePVal p k a) (weirSylowN p k a) :=
      { toFun := fun c =>
          ∑ e : (i : Fin (k + 1)) → Fin (a i + 1),
            c e • (Submodule.Quotient.mk (pureTensor (basisVec e)) :
              Coinv K (basePVal p k a) (weirSylowN p k a))
        map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c => by simp [mul_smul, Finset.smul_sum] }
    refine ⟨lift, ?_⟩
    refine LinearMap.ext fun c => ?_
    simp only [LinearMap.comp_apply, lift, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
      steinbergMap, coinvSymMap, Submodule.liftQ_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    rw [symMap_pureTensor]
    rw [← Fintype.prod_equiv (blockEquiv p k a) _ _ (fun y => rfl)]
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.prod_prod_type]
    have hinner : ∀ r : Fin (a i),
        (∏ _s : Fin (p ^ (i : ℕ)),
          (basisVec e (blockEquiv p k a ⟨i, r, _s⟩) 0 • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) +
            basisVec e (blockEquiv p k a ⟨i, r, _s⟩) 1 • MvPolynomial.X 1)) =
        if (r : ℕ) < (e i : ℕ) then (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (p ^ (i : ℕ))
          else MvPolynomial.X 1 ^ (p ^ (i : ℕ)) := by
      intro r
      have hpt : ∀ s : Fin (p ^ (i : ℕ)),
          basisVec e (blockEquiv p k a ⟨i, r, s⟩) 0 • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) +
            basisVec e (blockEquiv p k a ⟨i, r, s⟩) 1 • MvPolynomial.X 1 =
          if (r : ℕ) < (e i : ℕ) then (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)
            else MvPolynomial.X 1 := by
        intro s
        dsimp only [basisVec]
        rw [Equiv.symm_apply_apply]
        split_ifs <;> simp
      simp_rw [hpt, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      split_ifs <;> rfl
    simp_rw [hinner]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hcard1 : (Finset.univ.filter fun r : Fin (a i) => (r : ℕ) < (e i : ℕ)).card = (e i : ℕ) := by
      have he : (e i : ℕ) ≤ a i := Nat.lt_succ_iff.mp (e i).isLt
      have hbij : (Finset.univ.filter fun r : Fin (a i) => (r : ℕ) < (e i : ℕ)).card =
          Fintype.card (Fin (e i : ℕ)) := by
        refine Finset.card_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r₁ _ r₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro s _
          exact ⟨⟨s.1, lt_of_lt_of_le s.2 he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, rfl⟩
      rw [hbij, Fintype.card_fin]
    have hcard2 : (Finset.univ.filter fun r : Fin (a i) => ¬ (r : ℕ) < (e i : ℕ)).card =
        a i - (e i : ℕ) := by
      have he : (e i : ℕ) ≤ a i := Nat.lt_succ_iff.mp (e i).isLt
      have hbij : (Finset.univ.filter fun r : Fin (a i) => ¬ (r : ℕ) < (e i : ℕ)).card =
          Fintype.card (Fin (a i - (e i : ℕ))) := by
        refine Finset.card_bij (fun r hr => ⟨r.1 - (e i : ℕ), by
          have := (Finset.mem_filter.mp hr).2; have := r.isLt; omega⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r₁ hr₁ r₂ hr₂ h
          have h1 := (Finset.mem_filter.mp hr₁).2
          have h2 := (Finset.mem_filter.mp hr₂).2
          have hv := Fin.mk.inj h
          exact Fin.ext (by omega)
        · intro s _
          refine ⟨⟨s.1 + (e i : ℕ), by have := s.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by simp)⟩
      rw [hbij, Fintype.card_fin]
    rw [hcard1, hcard2]
  -- 2. Injectivity of steinbergMap
  have hinj : Function.Injective (steinbergMap p k a K) := by
    intro c₁ c₂ h
    have hzero : steinbergMap p k a K (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
    suffices hc : c₁ - c₂ = 0 from sub_eq_zero.mp hc
    funext e₀
    let deg : ((i : Fin (k + 1)) → Fin (a i + 1)) → (Fin 2 →₀ ℕ) := fun e =>
      Finsupp.single (0 : Fin 2) (∑ i : Fin (k + 1), (e i : ℕ) * p ^ (i : ℕ)) +
        Finsupp.single (1 : Fin 2) (∑ i : Fin (k + 1), (a i - (e i : ℕ)) * p ^ (i : ℕ))
    have hcoeff := congrArg (MvPolynomial.coeff (deg e₀)) hzero
    simp only [steinbergMap, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_smul, smul_eq_mul, steinbergBasisPoly_eq_monomial,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single e₀] at hcoeff
    · simpa [deg] using hcoeff
    · intro e _ hene
      have hdeg_ne : deg e ≠ deg e₀ := by
        intro hdeq
        have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) hdeq
        simp only [deg, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0).symm, add_zero] at h0
        have heq := baseP_digits_injective p hp.out.one_lt k (fun i => (e i : ℕ))
          (fun i => (e₀ i : ℕ))
          (fun i => lt_of_le_of_lt (Nat.lt_succ_iff.mp (e i).isLt) (ha i))
          (fun i => lt_of_le_of_lt (Nat.lt_succ_iff.mp (e₀ i).isLt) (ha i)) h0
        exact hene (funext fun i => Fin.ext (congrFun heq i))
      have hne' : (Finsupp.single (0 : Fin 2) (∑ i : Fin (k + 1), (e i : ℕ) * p ^ (i : ℕ)) +
          Finsupp.single (1 : Fin 2) (∑ i : Fin (k + 1), (a i - (e i : ℕ)) * p ^ (i : ℕ))) ≠ deg e₀ :=
        hdeg_ne
      simp [hne']
    · intro hmem; exact absurd (Finset.mem_univ e₀) hmem
  -- 3. SL_2(K)-invariance of LinearMap.range (steinbergMap p k a K)
  have hinv : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) K) (x : MvPolynomial (Fin 2) K),
      x ∈ LinearMap.range (steinbergMap p k a K) →
      slPolyAct g x ∈ LinearMap.range (steinbergMap p k a K) := by
    intro g x hx
    obtain ⟨c, rfl⟩ := hx
    simp only [steinbergMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
    refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_
    unfold steinbergBasisPoly
    rw [map_prod]
    have hfactor : ∀ i : Fin (k + 1),
        ∃ coeff : Fin (a i + 1) → K,
          slPolyAct g ((MvPolynomial.X 0 ^ (p ^ (i : ℕ))) ^ (e i : ℕ) *
              (MvPolynomial.X 1 ^ (p ^ (i : ℕ))) ^ (a i - (e i : ℕ))) =
            ∑ r : Fin (a i + 1), coeff r •
              ((MvPolynomial.X 0 ^ (p ^ (i : ℕ))) ^ (r : ℕ) *
                (MvPolynomial.X 1 ^ (p ^ (i : ℕ))) ^ (a i - (r : ℕ))) := by
      intro i
      rw [map_mul, map_pow, map_pow, map_pow, map_pow]
      have hX0 : slPolyAct g (MvPolynomial.X (0 : Fin 2)) ^ (p ^ (i : ℕ)) =
          (g.1 0 0 ^ (p ^ (i : ℕ))) • (MvPolynomial.X (0 : Fin 2) ^ (p ^ (i : ℕ))) +
            (g.1 1 0 ^ (p ^ (i : ℕ))) • (MvPolynomial.X (1 : Fin 2) ^ (p ^ (i : ℕ))) := by
        simp only [slPolyAct, MvPolynomial.aeval_X, Fin.sum_univ_two]
        rw [add_pow_char_pow, smul_pow, smul_pow]
      have hX1 : slPolyAct g (MvPolynomial.X (1 : Fin 2)) ^ (p ^ (i : ℕ)) =
          (g.1 0 1 ^ (p ^ (i : ℕ))) • (MvPolynomial.X (0 : Fin 2) ^ (p ^ (i : ℕ))) +
            (g.1 1 1 ^ (p ^ (i : ℕ))) • (MvPolynomial.X (1 : Fin 2) ^ (p ^ (i : ℕ))) := by
        simp only [slPolyAct, MvPolynomial.aeval_X, Fin.sum_univ_two]
        rw [add_pow_char_pow, smul_pow, smul_pow]
      rw [hX0, hX1]
      let A : MvPolynomial (Fin 2) K := MvPolynomial.X (0 : Fin 2) ^ (p ^ (i : ℕ))
      let B : MvPolynomial (Fin 2) K := MvPolynomial.X (1 : Fin 2) ^ (p ^ (i : ℕ))
      obtain ⟨c₁, hc₁⟩ := linear_comb_binary_pow A B
        (g.1 0 0 ^ (p ^ (i : ℕ))) (g.1 1 0 ^ (p ^ (i : ℕ))) (e i : ℕ)
      obtain ⟨c₂, hc₂⟩ := linear_comb_binary_pow A B
        (g.1 0 1 ^ (p ^ (i : ℕ))) (g.1 1 1 ^ (p ^ (i : ℕ))) (a i - (e i : ℕ))
      rw [hc₁, hc₂]
      obtain ⟨c₃, hc₃⟩ := linear_comb_binary_mul A B c₁ c₂
      have he : (e i : ℕ) + (a i - (e i : ℕ)) = a i :=
        Nat.add_sub_of_le (Nat.lt_succ_iff.mp (e i).isLt)
      have he1 : (e i : ℕ) + (a i - (e i : ℕ)) + 1 = a i + 1 := by omega
      refine ⟨fun r => c₃ (Fin.cast he1.symm r), ?_⟩
      rw [hc₃]
      refine Fintype.sum_equiv (finCongr he1) _ _ fun r => ?_
      simp [finCongr, he, A, B]
    choose coeff hcoeff using hfactor
    simp_rw [hcoeff]
    rw [Fintype.prod_sum]
    refine ⟨fun e' => ∏ i : Fin (k + 1), coeff i (e' i), ?_⟩
    change (∑ e' : (i : Fin (k + 1)) → Fin (a i + 1),
        (∏ i : Fin (k + 1), coeff i (e' i)) • steinbergBasisPoly p k a K e') = _
    refine Finset.sum_congr rfl fun e' _ => ?_
    simp only [steinbergBasisPoly, Algebra.smul_def, Finset.prod_mul_distrib, map_prod]
  -- 4. Dimension of the image
  have hdim : Module.finrank K (LinearMap.range (steinbergMap p k a K)) =
      ∏ i : Fin (k + 1), (a i + 1) := by
    rw [← (LinearEquiv.ofInjective (steinbergMap p k a K) hinj).finrank_eq]
    simp [SteinbergSpace, Fintype.card_pi]
  exact ⟨hlift, hinj, hinv, hdim⟩

theorem OMA.solution : type_of% @OMA.S_mo_511493.main :=
  ⟨part_1a, part_1b, part_2, part_3⟩
