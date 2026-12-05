import OMAStatements.S_mo_488582

open OMA.S_mo_488582 Finset

private lemma redG_fiber_card (p : ℕ) [Fact p.Prime] (n : ℕ) (b : Gn p n) :
    (Finset.univ.filter (fun b' : Gn p (n + 1) => redG p n b' = b)).card = p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne'⟩
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero (n + 1) hp.ne'⟩
  let f : Fin p → Gn p (n + 1) := fun j => (b.val + j.val * p ^ n : ℕ)
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    have hlt1 : b.val + j₁.val * p ^ n < p ^ (n + 1) := by
      have hb : b.val < p ^ n := b.val_lt
      have hj : j₁.val + 1 ≤ p := j₁.isLt
      calc b.val + j₁.val * p ^ n < p ^ n + j₁.val * p ^ n := by omega
        _ = (j₁.val + 1) * p ^ n := by ring
        _ ≤ p * p ^ n := Nat.mul_le_mul_right _ hj
        _ = p ^ (n + 1) := by rw [pow_succ']
    have hlt2 : b.val + j₂.val * p ^ n < p ^ (n + 1) := by
      have hb : b.val < p ^ n := b.val_lt
      have hj : j₂.val + 1 ≤ p := j₂.isLt
      calc b.val + j₂.val * p ^ n < p ^ n + j₂.val * p ^ n := by omega
        _ = (j₂.val + 1) * p ^ n := by ring
        _ ≤ p * p ^ n := Nat.mul_le_mul_right _ hj
        _ = p ^ (n + 1) := by rw [pow_succ']
    have hval := congrArg ZMod.val h
    simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
    have hmul : j₁.val * p ^ n = j₂.val * p ^ n := by omega
    have hj : j₁.val = j₂.val := Nat.eq_of_mul_eq_mul_right (pow_pos hp n) hmul
    exact Fin.ext hj
  have hset : Finset.univ.filter (fun b' : Gn p (n + 1) => redG p n b' = b) =
      Finset.univ.image f := by
    ext b'
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hb'
      have hcast : (b'.val : Gn p n) = b := by
        have := hb'
        unfold redG at this
        simpa [ZMod.castHom_apply, ZMod.natCast_zmod_val] using this
      have hmod : b'.val % p ^ n = b.val := by
        have := congrArg ZMod.val hcast
        rw [ZMod.val_natCast] at this
        exact this
      have hdiv_lt : b'.val / p ^ n < p := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp n)]
        exact lt_of_lt_of_eq b'.val_lt (pow_succ' p n)
      refine ⟨⟨b'.val / p ^ n, hdiv_lt⟩, ?_⟩
      simp only [f]
      have heq : b.val + b'.val / p ^ n * p ^ n = b'.val := by
        rw [← hmod, mul_comm, add_comm]
        exact Nat.div_add_mod b'.val (p ^ n)
      rw [heq, ZMod.natCast_zmod_val]
    · rintro ⟨j, rfl⟩
      simp only [f, redG]
      rw [map_natCast, Nat.cast_add, Nat.cast_mul]
      have hzero : ((p ^ n : ℕ) : Gn p n) = 0 := ZMod.natCast_self (p ^ n)
      rw [hzero, mul_zero, add_zero, ZMod.natCast_zmod_val]
  rw [hset, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

theorem OMA.solution : type_of% @OMA.S_mo_488582.main := by
  intro p hp n x
  have hlin :
      (proj p (res p (n + 1))).comp (cor p (redA p n)) =
        (p : ℤ_[p]) • ((cor p (redG p n)).comp (proj p (res p n))) := by
    refine AddMonoidAlgebra.lhom_ext' fun ab => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, AddMonoidAlgebra.lsingle_apply]
    change proj p (res p (n + 1)) (cor p (redA p n) (AddMonoidAlgebra.single ab 1)) =
      (p : ℤ_[p]) • cor p (redG p n) (proj p (res p n) (AddMonoidAlgebra.single ab 1))
    rcases ab with ⟨a, b⟩
    have hcorA : cor p (redA p n) (AddMonoidAlgebra.single (a, b) (1 : ℤ_[p])) =
        ∑ ab' ∈ Finset.univ.filter (fun ab' : An p (n + 1) => redA p n ab' = (a, b)),
          AddMonoidAlgebra.single ab' (1 : ℤ_[p]) := by
      simp [cor]
    have hproj1 : proj p (res p n) (AddMonoidAlgebra.single (a, b) (1 : ℤ_[p])) =
        AddMonoidAlgebra.single a (1 : ℤ_[p]) := by
      change AddMonoidAlgebra.mapDomain (res p n) (AddMonoidAlgebra.single (a, b) (1 : ℤ_[p])) = _
      rw [AddMonoidAlgebra.mapDomain_single]
      rfl
    have hcorG : cor p (redG p n) (AddMonoidAlgebra.single a (1 : ℤ_[p])) =
        ∑ a' ∈ Finset.univ.filter (fun a' : Gn p (n + 1) => redG p n a' = a),
          AddMonoidAlgebra.single a' (1 : ℤ_[p]) := by
      simp [cor]
    rw [hcorA, hproj1, hcorG, map_sum]
    have hfilter :
        Finset.univ.filter (fun ab' : An p (n + 1) => redA p n ab' = (a, b)) =
        (Finset.univ.filter (fun a' : Gn p (n + 1) => redG p n a' = a)) ×ˢ
        (Finset.univ.filter (fun b' : Gn p (n + 1) => redG p n b' = b)) := by
      ext ⟨a', b'⟩
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      change (redG p n a', redG p n b') = (a, b) ↔ redG p n a' = a ∧ redG p n b' = b
      exact Prod.ext_iff
    rw [hfilter, Finset.sum_product]
    have hterm : ∀ a' b', proj p (res p (n + 1)) (AddMonoidAlgebra.single (a', b') (1 : ℤ_[p])) =
        AddMonoidAlgebra.single a' (1 : ℤ_[p]) := by
      intro a' b'
      change AddMonoidAlgebra.mapDomain (res p (n + 1))
        (AddMonoidAlgebra.single (a', b') (1 : ℤ_[p])) = _
      rw [AddMonoidAlgebra.mapDomain_single]
      rfl
    simp_rw [hterm, Finset.sum_const, redG_fiber_card p n b, ← Nat.cast_smul_eq_nsmul (ℤ_[p]),
      ← Finset.smul_sum]
  exact LinearMap.congr_fun hlin x
