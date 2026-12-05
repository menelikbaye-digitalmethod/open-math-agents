import OMAStatements.S_mo_356122

-- Problem: On automorphism group (https://mathoverflow.net/questions/356122)
-- Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)
-- Part 1: Aut(Z/3) ≅ (Z/3)ˣ ≅ Z/2 ≅ U_2(F_2).
-- Part 2: for odd p, U_2(F_p) ≅ Z/p, and no group has an automorphism group of odd prime order:
-- such a group is abelian of exponent 2, and a transvection gives an involutive automorphism
-- unless the group has at most 2 elements, in which case the automorphism group is trivial.

namespace OMA.P_mo_356122

open OMA.S_mo_356122

/-- `U_2(F_p)` is the cyclic group `Z/p`, via the `(0,1)` entry. -/
def u2Equiv (p : ℕ) : Multiplicative (ZMod p) ≃* U 2 p where
  toFun c := ⟨!![1, Multiplicative.toAdd c; 0, 1], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩
  invFun M := Multiplicative.ofAdd (M.1 0 1)
  left_inv c := by simp
  right_inv M := by
    apply Subtype.ext
    have h := M.2
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using (h 0 0 le_rfl).symm
    · simp
    · simpa using (h 1 0 (by decide)).symm
    · simpa using (h 1 1 le_rfl).symm
  map_mul' a b := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- If `Aut G` is cyclic then `G` is abelian (`G / Z(G)` embeds in `Aut G`). -/
theorem comm_of_aut_cyclic {G H : Type*} [Group G] [Group H] [IsCyclic H] (e : MulAut G ≃* H)
    (a b : G) : a * b = b * a := by
  refine commutative_of_cyclic_center_quotient (e.toMonoidHom.comp (MulAut.conj (G := G))) ?_ a b
  intro x hx
  rw [MonoidHom.mem_ker] at hx
  have hx' : MulAut.conj x = 1 := by
    apply e.injective
    simpa using hx
  rw [Subgroup.mem_center_iff]
  intro y
  have h := DFunLike.congr_fun hx' y
  simp only [MulAut.conj_apply, MulAut.one_apply] at h
  calc y * x = (x * y * x⁻¹) * x := by rw [h]
    _ = x * y := by group

/-- If `Aut G` has odd prime order, every involutive automorphism of `G` is the identity. -/
theorem aut_eq_one_of_invol {G H : Type*} [Group G] [Group H] {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hH : Nat.card H = p) (e : MulAut G ≃* H) (σ : MulAut G)
    (hσ : ∀ x, σ (σ x) = x) : σ = 1 := by
  have h2 : σ ^ 2 = 1 := by
    ext y
    rw [pow_two]
    exact hσ y
  have hpow : (e σ) ^ p = 1 := by
    rw [← hH]
    exact pow_card_eq_one'
  have h2' : (e σ) ^ 2 = 1 := by rw [← map_pow, h2, map_one]
  have hcop : Nat.gcd p 2 = 1 := (Nat.coprime_primes hp Nat.prime_two).2 hp2
  have h1 : e σ = 1 := by
    have h := pow_gcd_eq_one.2 ⟨hpow, h2'⟩
    rwa [hcop, pow_one] at h
  exact e.injective (by simpa using h1)

open Module Submodule in
/-- In a vector space over `F_2`, two distinct nonzero vectors `a`, `b` give a transvection
`x ↦ x + f(x) • a` (with `f a = 0`, `f b ≠ 0`) which is an involution moving `b`. -/
theorem exists_transvection {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {a b : V}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ∃ T : V ≃+ V, (∀ x, T (T x) = x) ∧ T b ≠ b := by
  have hmem : b ∉ Submodule.span (ZMod 2) {a} := by
    intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases h01 c with h0 | h0
    · rw [h0, zero_smul] at hc
      exact hb hc.symm
    · rw [h0, one_smul] at hc
      exact hab hc
  obtain ⟨f, hfb, hf⟩ := exists_dual_map_eq_bot_of_notMem hmem inferInstance
  have fa : f a = 0 := by
    have h : f a ∈ Submodule.map f (Submodule.span (ZMod 2) {a}) :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self a)
    rw [hf] at h
    simpa using h
  have hinv : ∀ x : V, (x + f x • a) + f (x + f x • a) • a = x := by
    intro x
    rw [map_add, map_smul, fa, smul_zero, add_zero, add_assoc, ← add_smul,
      CharTwo.add_self_eq_zero (f x), zero_smul, add_zero]
  refine ⟨{ toFun := fun x => x + f x • a
            invFun := fun x => x + f x • a
            left_inv := hinv
            right_inv := hinv
            map_add' := fun x y => by
              show x + y + f (x + y) • a = x + f x • a + (y + f y • a)
              rw [map_add, add_smul]
              abel }, fun x => hinv x, ?_⟩
  intro h
  have h' : b + f b • a = b := h
  have h0 : f b • a = 0 := add_left_cancel (h'.trans (add_zero b).symm)
  rcases smul_eq_zero.1 h0 with h1 | h1
  · exact hfb h1
  · exact ha h1

/-- An abelian group of exponent 2 whose involutive automorphisms are all trivial has at most
one non-identity element. -/
theorem all_nontrivial_eq {G : Type*} [CommGroup G] (hinv : ∀ x : G, x * x = 1)
    (hsq : ∀ σ : MulAut G, (∀ x, σ (σ x) = x) → σ = 1) (a b : G) (ha : a ≠ 1) (hb : b ≠ 1) :
    a = b := by
  by_contra hab
  let _ : Module (ZMod 2) (Additive G) :=
    AddCommGroup.zmodModule (n := 2) (fun x => by rw [two_nsmul]; exact hinv x.toMul)
  obtain ⟨T, hT, hTb⟩ := exists_transvection (V := Additive G) (a := Additive.ofMul a)
    (b := Additive.ofMul b) ha hb hab
  let σ : MulAut G :=
    { toFun := fun x => (T (Additive.ofMul x)).toMul
      invFun := fun x => (T (Additive.ofMul x)).toMul
      left_inv := fun x => hT (Additive.ofMul x)
      right_inv := fun x => hT (Additive.ofMul x)
      map_mul' := fun x y => map_add T (Additive.ofMul x) (Additive.ofMul y) }
  have h1 : σ = 1 := hsq σ (fun x => hT (Additive.ofMul x))
  apply hTb
  have h2 := DFunLike.congr_fun h1 b
  exact h2

/-- No group has an automorphism group of odd prime order. -/
theorem no_aut_odd_prime {G H : Type*} [Group G] [Group H] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hH : Nat.card H = p) (e : MulAut G ≃* H) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic H := isCyclic_of_prime_card hH
  have hc : ∀ a b : G, a * b = b * a := comm_of_aut_cyclic e
  have hsq : ∀ σ : MulAut G, (∀ x, σ (σ x) = x) → σ = 1 :=
    fun σ hσ => aut_eq_one_of_invol hp hp2 hH e σ hσ
  have hinv : ∀ x : G, x * x = 1 := by
    intro x
    let σ : MulAut G :=
      { toFun := fun y => y⁻¹, invFun := fun y => y⁻¹, left_inv := inv_inv, right_inv := inv_inv,
        map_mul' := fun y z => by rw [mul_inv_rev, hc] }
    have hσ : σ = 1 := hsq σ (fun y => inv_inv y)
    have h := DFunLike.congr_fun hσ x
    have h' : x⁻¹ = x := h
    have h3 := inv_mul_cancel x
    rwa [h'] at h3
  have hall : ∀ a b : G, a ≠ 1 → b ≠ 1 → a = b :=
    @all_nontrivial_eq G (@CommGroup.mk G _ hc) hinv hsq
  have htriv : ∀ σ : MulAut G, σ = 1 := by
    intro σ
    ext x
    by_cases hx : x = 1
    · rw [hx]
      exact map_one σ
    · have hσx : σ x ≠ 1 := fun h => hx (σ.injective (h.trans (map_one σ).symm))
      exact hall (σ x) x hσx hx
  have hH1 : ∀ h : H, h = 1 := fun h => by
    have h1 := htriv (e.symm h)
    have h2 := congrArg e h1
    simpa using h2
  have : Subsingleton H := ⟨fun x y => by rw [hH1 x, hH1 y]⟩
  have h1 := Nat.card_of_subsingleton (1 : H)
  have h2 := hp.one_lt
  omega

end OMA.P_mo_356122

open OMA.S_mo_356122 OMA.P_mo_356122 in
theorem OMA.solution : type_of% @OMA.S_mo_356122.main := by
  refine ⟨⟨Multiplicative (ZMod 3), inferInstance, ⟨?_⟩⟩, ?_⟩
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have e1 : MulAut (Multiplicative (ZMod 3)) ≃* (ZMod 3)ˣ :=
      (IsCyclic.mulAutMulEquiv (Multiplicative (ZMod 3))).trans
        (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])
    have h1 : Nat.card (ZMod 3)ˣ = 2 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
    have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    exact e1.trans ((mulEquivOfPrimeCardEq h1 h2).trans (u2Equiv 2))
  · rintro p hp hp2 ⟨G, hG, ⟨e⟩⟩
    have : Fact p.Prime := ⟨hp⟩
    have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    exact no_aut_odd_prime hp hp2 hcard (e.trans (u2Equiv p).symm)
