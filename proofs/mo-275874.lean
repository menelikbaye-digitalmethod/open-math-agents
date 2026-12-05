import OMAStatements.S_mo_275874

/-!
For two distinct tuples of summands, fix a coordinate where they differ.
Replacing its automorphism injects the collision fiber times the nonzero
vectors into the full space of tuples of automorphisms. The resulting energy
bound yields a choice whose sumset covers more than half the vector space.
Adding that sumset to itself covers the whole space.
-/

open Finset

namespace MO275874Proof

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem exists_map_of_ne_zero
    {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ e : V ≃ₗ[K] V, e u = v := by
  let f : K →ₗ[K] V := (LinearMap.id : K →ₗ[K] K).smulRight u
  let g : K →ₗ[K] V := (LinearMap.id : K →ₗ[K] K).smulRight v
  have hf : Function.Injective f := fun a b h => smul_left_injective K hu h
  have hg : Function.Injective g := fun a b h => smul_left_injective K hv h
  let ef := LinearEquiv.ofInjective f hf
  let eg := LinearEquiv.ofInjective g hg
  let _ : FiniteDimensional K f.range := LinearMap.finiteDimensional_range f
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq (ef.symm.trans eg)
  have h := he (ef 1)
  change ((eg (ef.symm (ef 1)) : g.range) : V) = e ((ef 1 : f.range) : V) at h
  refine ⟨e, ?_⟩
  simpa [ef, eg, f, g] using h.symm

private noncomputable def rotate (u v : V) : V ≃ₗ[K] V := by
  classical
  exact if h : u ≠ 0 ∧ v ≠ 0 then (exists_map_of_ne_zero (K := K) h.1 h.2).choose
    else LinearEquiv.refl K V

private theorem rotate_apply {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    rotate (K := K) u v u = v := by
  classical
  have h : u ≠ 0 ∧ v ≠ 0 := ⟨hu, hv⟩
  simp only [rotate, dif_pos h]
  exact (exists_map_of_ne_zero (K := K) hu hv).choose_spec

section Collisions

variable {C I : Type*} [Fintype I] [DecidableEq I]

private def value (a : C → V) (g : I → V ≃ₗ[K] V) (u : I → C) : V :=
  ∑ i, g i (a (u i))

private theorem agree_image_diff_at {a : C → V} {u v : I → C}
    {g h : I → V ≃ₗ[K] V} {i : I}
    (hg : value a g u = value a g v) (hh : value a h u = value a h v)
    (hrest : ∀ j, j ≠ i → g j = h j) :
    g i (a (u i) - a (v i)) = h i (a (u i) - a (v i)) := by
  have zero_of_equal (t : I → V ≃ₗ[K] V) (ht : value a t u = value a t v) :
      ∑ j, t j (a (u j) - a (v j)) = 0 := by
    simpa only [map_sub, Finset.sum_sub_distrib, sub_eq_zero, value] using ht
  have cut (t : I → V ≃ₗ[K] V) :
      t i (a (u i) - a (v i)) +
        ∑ j ∈ univ.erase i, t j (a (u j) - a (v j)) =
      ∑ j, t j (a (u j) - a (v j)) :=
    add_sum_erase univ (fun j => t j (a (u j) - a (v j))) (mem_univ i)
  have rest :
      (∑ j ∈ univ.erase i, g j (a (u j) - a (v j))) =
      ∑ j ∈ univ.erase i, h j (a (u j) - a (v j)) :=
    sum_congr rfl fun j hj => by rw [hrest j (ne_of_mem_erase hj)]
  have eqg := (cut g).trans (zero_of_equal g hg)
  have eqh := (cut h).trans (zero_of_equal h hh)
  rw [rest] at eqg
  exact add_right_cancel (eqg.trans eqh.symm)

/-- For a fixed distinct pair of input tuples, varying one coordinate injects the
collision family times the nonzero vectors into all tuples of automorphisms. -/
private theorem collision_bound [Fintype V] [Fintype (V ≃ₗ[K] V)]
    (a : C → V) (ha : Function.Injective a)
    (u v : I → C) (hne : u ≠ v) :
    (Fintype.card V - 1) *
        Nat.card {g : I → V ≃ₗ[K] V // value a g u = value a g v}
      ≤ Fintype.card (I → V ≃ₗ[K] V) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by
    by_contra! h
    exact hne (funext h)
  let d : V := a (u i) - a (v i)
  have hd : d ≠ 0 := sub_ne_zero.mpr (ha.ne hi)
  let G := {g : I → V ≃ₗ[K] V // value a g u = value a g v}
  let NZ := {x : V // x ≠ 0}
  let update : NZ × G → (I → V ≃ₗ[K] V) := fun (z, g) =>
    Function.update g.val i ((g.val i).trans (rotate ((g.val i) d) z.val))
  have moved (x : NZ × G) : update x i d = x.1.val := by
    simp only [update, Function.update_self, LinearEquiv.trans_apply]
    exact rotate_apply ((x.2.val i).map_ne_zero_iff.mpr hd) x.1.property
  have inj : Function.Injective update := by
    intro x y h
    have hz : x.1 = y.1 := Subtype.ext <|
      (moved x).symm.trans ((congrArg (fun t : I → V ≃ₗ[K] V => t i d) h).trans (moved y))
    have hrest (j : I) (hj : j ≠ i) : x.2.val j = y.2.val j := by
      have hdj := congrFun h j
      simpa only [update, Function.update_of_ne hj] using hdj
    have htarget : x.2.val i d = y.2.val i d :=
      agree_image_diff_at x.2.property y.2.property hrest
    have hi' : x.2.val i = y.2.val i := by
      have hat := congrFun h i
      simp only [update, Function.update_self] at hat
      rw [htarget, hz] at hat
      let R := rotate (K := K) (y.2.val i d) y.1.val
      apply LinearEquiv.ext
      intro w
      apply R.injective
      exact congrArg (fun e : V ≃ₗ[K] V => e w) hat
    apply Prod.ext hz
    apply Subtype.ext
    funext j
    by_cases hj : j = i
    · simpa [hj] using hi'
    · exact hrest j hj
  have subs : Nat.card (NZ × G) ≤ Nat.card (I → V ≃ₗ[K] V) :=
    Nat.card_le_card_of_injective update inj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := I → V ≃ₗ[K] V)] at subs
  have hz : Nat.card NZ = Fintype.card V - 1 := by
    rw [Nat.card_eq_fintype_card]
    simpa only [NZ, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ (0 : V)),
      Finset.card_univ] using (Fintype.card_subtype (fun x : V => x ≠ 0))
  rw [hz] at subs
  exact subs


private def pairEnergy {X : Type*} [Fintype X] [DecidableEq V] (f : X → V) : ℕ :=
  (univ.filter (fun p : X × X => f p.1 = f p.2)).card

omit [AddCommGroup V] in
private theorem energy_sums {X : Type*} [Fintype X] (f : X → V) [DecidableEq V] :
    pairEnergy f = ∑ u, ∑ v, if f u = f v then 1 else 0 := by
  classical
  let h (p : X × X) : ℕ := if f p.1 = f p.2 then 1 else 0
  calc
    _ = ∑ p, h p := (Finset.sum_boole (R := ℕ) (fun p : X × X => f p.1 = f p.2) univ).symm
    _ = _ := Fintype.sum_prod_type h

omit [AddCommGroup V] in
private theorem energy_support {X : Type*} [Fintype X] [DecidableEq V] (f : X → V) :
    Fintype.card X ^ 2 ≤ (univ.image f).card * pairEnergy f := by
  classical
  let s := univ.image f
  let r (y : V) := univ.filter (fun x => f x = y)
  let p := univ.filter (fun q : X × X => f q.1 = f q.2)
  have hr : ∑ y ∈ s, (r y).card = Fintype.card X := by
    symm
    exact card_eq_sum_card_fiberwise (s := (univ : Finset X))
      (t := s) (f := f) (fun x _ => mem_image_of_mem _ (mem_univ x))
  have hep (y : V) : p.filter (fun q => f q.1 = y) = r y ×ˢ r y := by
    ext q
    simp only [p, r, mem_filter, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨h, hy⟩
      exact ⟨hy, h.symm.trans hy⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₁.trans h₂.symm, h₁⟩
  have he : pairEnergy f = ∑ y ∈ s, (r y).card ^ 2 := by
    change p.card = _
    rw [card_eq_sum_card_fiberwise (s := p) (t := s) (f := fun q => f q.1)
      (fun q _ => mem_image_of_mem _ (mem_univ q.1))]
    simp only [hep, card_product, pow_two]
  have h := sum_mul_sq_le_sq_mul_sq (R := ℕ) s (fun _ => 1) (fun y => (r y).card)
  simpa only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, hr, ← he] using h

private theorem some_small_energy [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype (V ≃ₗ[K] V)] (a : C → V) (ha : Function.Injective a) :
    ∃ g : I → V ≃ₗ[K] V, (Fintype.card V - 1) * pairEnergy (value a g)
      ≤ Fintype.card (I → C) ^ 2 + (Fintype.card V - 1) * Fintype.card (I → C) := by
  classical
  let m := Fintype.card V - 1
  let T := Fintype.card (I → C)
  let G := Fintype.card (I → V ≃ₗ[K] V)
  have hc (u v : I → C) :
      m * (∑ g : I → V ≃ₗ[K] V, if value a g u = value a g v then 1 else 0)
        ≤ G + (if u = v then m * G else 0) := by
    by_cases h : u = v
    · subst v
      simp [G]
    · rw [if_neg h, add_zero, Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact collision_bound a ha u v h
  have total : m * ∑ g : I → V ≃ₗ[K] V, pairEnergy (value a g) ≤ G * (T ^ 2 + m * T) := by
    calc
      _ = ∑ u : I → C, ∑ v : I → C,
          m * (∑ g : I → V ≃ₗ[K] V, if value a g u = value a g v then 1 else 0) := by
        simp only [energy_sums, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun _ _ => Finset.sum_comm
      _ ≤ ∑ u : I → C, ∑ v : I → C, (G + if u = v then m * G else 0) :=
        sum_le_sum fun u _ => sum_le_sum fun v _ => hc u v
      _ = _ := by
        simp [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_ite_eq, T]
        ring
  by_contra! bad
  let _ : Nonempty (I → V ≃ₗ[K] V) := ⟨fun _ => LinearEquiv.refl K V⟩
  have hs : (∑ _ : I → V ≃ₗ[K] V, (T ^ 2 + m * T)) <
      ∑ g : I → V ≃ₗ[K] V, m * pairEnergy (value a g) :=
    sum_lt_sum_of_nonempty univ_nonempty (fun g _ => bad g)
  simp only [sum_const, card_univ, smul_eq_mul, ← Finset.mul_sum] at hs
  exact (not_lt_of_ge total) hs

private theorem large_support [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype (V ≃ₗ[K] V)] (a : C → V) (ha : Function.Injective a)
    (hV : 3 ≤ Fintype.card V) (hC : Fintype.card V ^ 2 ≤ Fintype.card (I → C)) :
    ∃ g : I → V ≃ₗ[K] V, Fintype.card V < 2 * (univ.image (value a g)).card := by
  classical
  let N := Fintype.card V
  let T := Fintype.card (I → C)
  obtain ⟨g, hg⟩ := some_small_energy (K := K) (I := I) a ha
  let S := (univ.image (value a g)).card
  let E := pairEnergy (value a g)
  change (N - 1) * E ≤ T ^ 2 + (N - 1) * T at hg
  have hE : T ^ 2 ≤ S * E := energy_support (value a g)
  change 3 ≤ N at hV
  change N ^ 2 ≤ T at hC
  refine ⟨g, ?_⟩
  change N < 2 * S
  by_contra! hS
  have habs : 2 * (N - 1) * T ^ 2 ≤ N * (T ^ 2 + (N - 1) * T) := by
    calc
      _ ≤ 2 * (N - 1) * (S * E) := Nat.mul_le_mul_left _ hE
      _ = (2 * S) * ((N - 1) * E) := by ring
      _ ≤ _ := Nat.mul_le_mul hS hg
  have ht : 0 < T := (by positivity : 0 < N ^ 2).trans_le hC
  have hfactor : (2 * (N - 1) * T) * T ≤ (N * T + N * (N - 1)) * T := by
    convert habs using 1 <;> ring
  have hcancel := Nat.le_of_mul_le_mul_right hfactor ht
  have hnum : N * (N - 1) < (N - 2) * T := by
    calc
      _ < N ^ 2 := by
        rw [pow_two]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ ≤ T := hC
      _ ≤ _ := by
        simpa using Nat.mul_le_mul_right T (show 1 ≤ N - 2 by omega)
  have harith : 2 * (N - 1) * T = N * T + (N - 2) * T := by
    rw [← Nat.add_mul]
    congr 1
    omega
  rw [harith] at hcancel
  omega

end Collisions

private theorem cover_by_add [Fintype V] [DecidableEq V] (S : Finset V)
    (hS : Fintype.card V < 2 * S.card) (v : V) :
    ∃ x ∈ S, ∃ y ∈ S, x + y = v := by
  let T := S.image (fun y => v - y)
  have hc : T.card = S.card :=
    card_image_of_injective S (fun _ _ h => sub_right_inj.mp h)
  have hd : ¬ Disjoint S T := by
    intro h
    have hs := card_le_univ (S ∪ T)
    rw [card_union_of_disjoint h, hc] at hs
    omega
  obtain ⟨x, hx, h⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨y, hy, rfl⟩ := mem_image.mp h
  exact ⟨v - y, hx, y, hy, sub_add_cancel _ _⟩

private noncomputable instance autoFintype [Fintype V] : Fintype (V ≃ₗ[K] V) := by
  classical
  exact Fintype.ofInjective (fun e : V ≃ₗ[K] V => (e : V → V)) DFunLike.coe_injective

private theorem solve :
    ∀ ε : ℝ, 0 < ε → ∃ b : ℕ, 0 < b ∧ ∀ (F : Type) [Field F] [Fintype F] (n : ℕ)
    (A : Finset (Fin n → F)), (Fintype.card (Fin n → F) : ℝ) ^ ε ≤ A.card →
    ∃ T : Fin b → ((Fin n → F) ≃ₗ[F] (Fin n → F)), ∀ v : Fin n → F,
      ∃ a : Fin b → (Fin n → F), (∀ i, a i ∈ A) ∧ ∑ i, T i (a i) = v := by
  classical
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hkε : 2 < ε * (k : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ hε).mp hk
  have hk0 : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    norm_num [this] at hkε
  have hkk : 0 < k + k := by omega
  refine ⟨k + k, hkk, ?_⟩
  intro F _ _ n A hA
  let V := Fin n → F
  let N := Fintype.card V
  let _ : Nonempty V := ⟨0⟩
  have hN0 : 0 < N := Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN0
  change (N : ℝ) ^ ε ≤ (A.card : ℝ) at hA
  by_cases hN3 : 3 ≤ N
  · letI : Fintype (V ≃ₗ[F] V) :=
      Fintype.ofInjective (fun e : V ≃ₗ[F] V => (e : V → V)) DFunLike.coe_injective
    have hpower : N ^ 2 ≤ A.card ^ k := by
      exact_mod_cast (show (N : ℝ) ^ (2 : ℕ) ≤ (A.card : ℝ) ^ k from
        calc
          _ = (N : ℝ) ^ (2 : ℝ) := by norm_num
          _ ≤ (N : ℝ) ^ (ε * k) := Real.rpow_le_rpow_of_exponent_le hN1 hkε.le
          _ = ((N : ℝ) ^ ε) ^ k := by
            rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
          _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hA _)
    have hpower' : Fintype.card V ^ 2 ≤ Fintype.card (Fin k → ↥A) := by
      simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, N] using hpower
    obtain ⟨g, hg⟩ := large_support (K := F) (V := V)
      (C := ↥A) (I := Fin k) Subtype.val Subtype.val_injective hN3 hpower'
    refine ⟨Fin.addCases g g, fun v => ?_⟩
    let S := (univ.image (value (K := F) (fun x : ↥A => x.val) g))
    obtain ⟨x, hx, y, hy, hxy⟩ := cover_by_add S hg v
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    obtain ⟨w, _, rfl⟩ := mem_image.mp hy
    refine ⟨Fin.addCases (fun i => (u i).val) (fun i => (w i).val), ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.addCases_left] using (u j).property
      · simpa only [Fin.addCases_right] using (w j).property
    · simpa only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, value] using hxy
  · have hfull : A = Finset.univ := by
      apply Finset.eq_univ_of_card
      change A.card = N
      have hle : A.card ≤ N := card_le_univ _
      have hpos : 0 < A.card := by
        have : (0 : ℝ) < (N : ℝ) ^ ε := Real.rpow_pos_of_pos (by exact_mod_cast hN0) _
        exact_mod_cast this.trans_le hA
      by_cases hN2 : N = 2
      · have htwo : (1 : ℝ) < (N : ℝ) ^ ε :=
          Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < N)) hε
        have : 1 < A.card := by exact_mod_cast htwo.trans_le hA
        omega
      · omega
    refine ⟨fun _ => LinearEquiv.refl F V, fun v => ?_⟩
    let i : Fin (k + k) := ⟨0, hkk⟩
    refine ⟨fun j => if j = i then v else 0, fun j => by simp [hfull], ?_⟩
    change (∑ j : Fin (k + k), if j = i then v else 0) = v
    simp

end MO275874Proof

theorem OMA.solution : type_of% @OMA.S_mo_275874.main :=
  MO275874Proof.solve
