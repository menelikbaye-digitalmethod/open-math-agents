import FormalConjectures.GreensOpenProblems.«12»

/-! Cartesian amplification for Green's Cayley Möbius ladder. The normalized
energy grows on powers of every proper, nonempty subset. A fixed loss in a
restricted counting estimate therefore suffices for the sharp inequality. -/

-- Credit: @perturbedmuffin
namespace OMA.R_Green12_green_12_R1
open Finset Filter
universe u

/-- Strictness in the additive-energy inequality for proper nonempty sets. -/
def H1 : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G),
    A.Nonempty → A.card < Fintype.card G →
    A.card^4 < Fintype.card G *
      (∑ z : G, (((A ×ˢ A).filter (fun t => t.1 - t.2 = z)).card)^2)

/-- A uniform multiplicative loss C is allowed, for sets of density at most
1/64 and energy at least sixteen times the random baseline. Sets
small enough for the diagonal construction have been excluded. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K] (B : Finset K),
    let N := Fintype.card K
    let E := ∑ z : K, (((B ×ˢ B).filter (fun t => t.1 - t.2 = z)).card)^2
    let V := Finset.univ.filter (fun t : (Fin 5 → K) × (Fin 5 → K) =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i+1, i+2} : Finset (Fin 5)), t.1 i + t.2 j ∈ B)
    64 * B.card ≤ N → N^6 < B.card^10 → 16 * B.card^4 ≤ N*E →
      B.card^15 ≤ C * (N^5 * V.card)

variable {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma diagonal_count (A : Finset G) :
    let V {K : Type u} [AddCommGroup K] [Fintype K] [DecidableEq K] (B : Finset K) :=
    Finset.univ.filter (fun t : (Fin 5 → K) × (Fin 5 → K) =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i+1, i+2} : Finset (Fin 5)), t.1 i + t.2 j ∈ B)
    Fintype.card G * A.card^5 ≤ (V A).card := by
  intro V
  let f (u : G × (Fin 5 → ↥A)) : (Fin 5 → G) × (Fin 5 → G) :=
    (fun _ => u.1, fun j => (u.2 j : G) - u.1)
  have hm : Set.MapsTo f (Finset.univ : Finset (G × (Fin 5 → ↥A))) (V A) := by
    intro u _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro _ j _
    simp [f]
  have hf : Function.Injective f := by
    rintro ⟨x,u⟩ ⟨y,v⟩ heq
    have hxy : x = y := congrArg (fun t => t.1 (0 : Fin 5)) heq
    subst y
    congr 1
    funext j
    apply Subtype.ext
    exact sub_left_inj.mp (congrArg (fun t => t.2 j) heq)
  have h := Finset.card_le_card_of_injOn f hm hf.injOn
  simpa [Fintype.card_prod, Fintype.card_fun] using h

lemma tuple_power (k : ℕ) (A : Finset G) :
    let V {K : Type u} [AddCommGroup K] [Fintype K] [DecidableEq K] (B : Finset K) :=
    Finset.univ.filter (fun t : (Fin 5 → K) × (Fin 5 → K) =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i+1, i+2} : Finset (Fin 5)), t.1 i + t.2 j ∈ B)
    (V (Fintype.piFinset fun _ : Fin k => A)).card = (V A).card ^ k := by
  intro V
  let e : (Fin k → (Fin 5 → G) × (Fin 5 → G)) ≃
      ((Fin 5 → Fin k → G) × (Fin 5 → Fin k → G)) :=
    { toFun := fun f => (fun i l => (f l).1 i, fun j l => (f l).2 j)
      invFun := fun f l => (fun i => f.1 i l, fun j => f.2 j l)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he : V (Fintype.piFinset (fun _ : Fin k => A)) =
      (Fintype.piFinset (fun _ : Fin k => V A)).map e.toEmbedding := by
    ext z
    simp only [Finset.mem_map_equiv, V, Finset.mem_filter, Finset.mem_univ,
      true_and, Fintype.mem_piFinset]
    exact ⟨fun h l i j hj => h i j hj l, fun h i j hj l => h l i j hj⟩
  rw [he, Finset.card_map, Fintype.card_piFinset]
  simp

omit [Fintype G] in
lemma differenceCount_power (k : ℕ) (A : Finset G) (z : Fin k → G) :
    let P := Fintype.piFinset fun _ : Fin k => A
    ((P ×ˢ P).filter (fun t => t.1 - t.2 = z)).card =
      ∏ i, ((A ×ˢ A).filter (fun t => t.1 - t.2 = z i)).card := by
  let e : (Fin k → G × G) ≃ ((Fin k → G) × (Fin k → G)) :=
    { toFun := fun t => (fun i => (t i).1, fun i => (t i).2)
      invFun := fun t i => (t.1 i, t.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let P := Fintype.piFinset fun _ : Fin k => A
  have he : (P ×ˢ P).filter (fun t => t.1 - t.2 = z) =
      (Fintype.piFinset (fun i : Fin k => (A ×ˢ A).filter (fun t => t.1 - t.2 = z i))).map
        e.toEmbedding := by
    ext t
    simp only [P, mem_map_equiv, mem_filter, mem_product, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h⟩ i
      exact ⟨⟨h₁ i, h₂ i⟩, congrFun h i⟩
    · intro h
      exact ⟨⟨fun i => (h i).1.1, fun i => (h i).1.2⟩, funext fun i => (h i).2⟩
  change ((P ×ˢ P).filter (fun t => t.1 - t.2 = z)).card = _
  rw [he, Finset.card_map, Fintype.card_piFinset]

lemma differenceEnergy_power (k : ℕ) (A : Finset G) :
    let E {K : Type u} [AddCommGroup K] [Fintype K] [DecidableEq K] (B : Finset K) :=
    ∑ z : K, (((B ×ˢ B).filter (fun t => t.1 - t.2 = z)).card)^2
    E (Fintype.piFinset fun _ : Fin k => A) = (E A)^k := by
  intro E
  simp only [E, differenceCount_power, ← Finset.prod_pow]
  calc
    _ = ∏ _ : Fin k, ∑ z : G, ((A ×ˢ A).filter (fun t => t.1 - t.2 = z)).card ^ 2 :=
      (Fintype.prod_sum (fun (_ : Fin k) (z : G) => ((A ×ˢ A).filter (fun t => t.1 - t.2 = z)).card ^ 2)).symm
    _ = _ := by simp

lemma eventually_separated_powers {a b : ℕ} (hab : a < b) (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, C * a^k < b^k := by
  by_cases ha : a = 0
  · filter_upwards [eventually_ge_atTop 1] with k hk
    simp [ha, Nat.ne_of_gt hk, Nat.zero_lt_of_lt hab]
  have hapos : 0 < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
  have hratio : 1 < (b : ℝ) / (a : ℝ) := (one_lt_div hapos).mpr (by exact_mod_cast hab)
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (C : ℝ) hratio
  filter_upwards [eventually_ge_atTop j] with k hk
  have hbound := hj.trans_le (pow_le_pow_right₀ hratio.le hk)
  rw [div_pow] at hbound
  have hh := (lt_div_iff₀ (pow_pos hapos k)).mp hbound
  exact_mod_cast hh

lemma structured_bound : H1 → H2 → ∀ {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (B : Finset K), ((B.card : ℝ) / Fintype.card K)^15 * (Fintype.card K : ℝ)^10 ≤
      ((Finset.univ.filter (fun t : (Fin 5 → K) × (Fin 5 → K) =>
        ∀ i : Fin 5, ∀ j ∈ ({i, i+1, i+2} : Finset (Fin 5)), t.1 i + t.2 j ∈ B)).card : ℝ) := by
  classical
  intro hEnergy hWeak K _ _ _ A
  obtain ⟨C, hC⟩ := hWeak
  let V {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K] (B : Finset K) :=
    Finset.univ.filter (fun t : (Fin 5 → K) × (Fin 5 → K) =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i+1, i+2} : Finset (Fin 5)), t.1 i + t.2 j ∈ B)
  let E {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K] (B : Finset K) :=
    ∑ z : K, (((B ×ˢ B).filter (fun t => t.1 - t.2 = z)).card)^2
  let a := A.card
  let N := Fintype.card K
  let T := (V A).card
  have hN : 0 < N := Fintype.card_pos
  have hsimple : N*a^5 ≤ T := diagonal_count A
  have ha : a ≤ N := A.card_le_univ
  have hnat : a^15 ≤ N^5*T := by
    by_cases hs : a^10 ≤ N^6
    · calc
        a^15 = a^10 * a^5 := by ring
        _ ≤ N^6 * a^5 := Nat.mul_le_mul_right _ hs
        _ = N^5 * (N*a^5) := by ring
        _ ≤ N^5*T := Nat.mul_le_mul_left _ hsimple
    by_cases hfull : a = N
    · have hall : A = Finset.univ := A.eq_univ_of_card hfull
      have hc : T = N^10 := by
        simp [T, V, hall, N, Fintype.card_prod]
        ring
      rw [hfull,hc]
      exact le_of_eq (by ring)
    have hpos : A.Nonempty := by
      apply Finset.card_pos.mp
      change 0 < a
      contrapose! hs
      simp [Nat.eq_zero_of_le_zero hs]
    have he : a^4 < N * E A := hEnergy A hpos (lt_of_le_of_ne ha hfull)
    by_contra! hfail
    have hw := (eventually_separated_powers (lt_of_le_of_ne ha hfull) 64).and
      ((eventually_separated_powers he 16).and
        ((eventually_separated_powers (show N^6 < a^10 by omega) 1).and
          (eventually_separated_powers hfail C)))
    obtain ⟨k, hd, hE, hsize, hloss⟩ := hw.exists
    let B := Fintype.piFinset (fun _ : Fin k => A)
    have hcB : B.card = a^k := by simp [B,a,Fintype.card_piFinset]
    have hcK : Fintype.card (Fin k → K) = N^k := by simp [N]
    have hcT : (V B).card = T^k := tuple_power k A
    have hcE : E B = (E A)^k := differenceEnergy_power k A
    have weak : 64 * B.card ≤ Fintype.card (Fin k → K) →
        (Fintype.card (Fin k → K))^6 < B.card^10 →
        16 * B.card^4 ≤ Fintype.card (Fin k → K) * E B →
        B.card^15 ≤ C * ((Fintype.card (Fin k → K))^5 * (V B).card) := hC B
    rw [hcB,hcK,hcE,hcT] at weak
    have swap (x i : ℕ) : (x^k)^i = (x^i)^k := by rw [←pow_mul, ←pow_mul, Nat.mul_comm]
    simp only [swap, ←mul_pow] at weak
    exact (not_le_of_gt hloss) (weak hd.le (by simpa using hsize) hE.le)
  change ((a : ℝ) / N)^15 * (N : ℝ)^10 ≤ (T : ℝ)
  have hnreal : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hnreal 15)]
  have hreal : (a : ℝ)^15 ≤ (N : ℝ)^5*T := by exact_mod_cast hnat
  calc
    _ ≤ ((N : ℝ)^5*T)*N^10 := by gcongr
    _ = _ := by ring

lemma tuple_filter_card_equiv {G : Type*} {K : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup K] [Fintype K] [DecidableEq K]
    (e : G ≃+ K) (A : Finset G) :
    ((Finset.univ : Finset ((Fin 5 → G) × (Fin 5 → G))).filter (fun t =>
      ∀ i : Fin 5, ∀ j ∈ ({i,i+1,i+2} : Finset (Fin 5)), t.1 i + t.2 j ∈ A)).card =
    ((Finset.univ : Finset ((Fin 5 → K) × (Fin 5 → K))).filter (fun t =>
      ∀ i : Fin 5, ∀ j ∈ ({i,i+1,i+2} : Finset (Fin 5)),
        t.1 i + t.2 j ∈ A.map e.toEquiv.toEmbedding)).card := by
  let z : ((Fin 5 → G) × (Fin 5 → G)) ≃ ((Fin 5 → K) × (Fin 5 → K)) :=
    { toFun := fun t => (fun i => e (t.1 i), fun j => e (t.2 j))
      invFun := fun t => (fun i => e.symm (t.1 i), fun j => e.symm (t.2 j))
      left_inv := fun t => by simp
      right_inv := fun t => by simp }
  rw [← Finset.card_map z.toEmbedding]
  apply congrArg Finset.card
  ext t
  simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
  change (∀ i : Fin 5, ∀ j ∈ ({i,i+1,i+2} : Finset (Fin 5)),
    e.symm (t.1 i) + e.symm (t.2 j) ∈ A) ↔
    (∀ i : Fin 5, ∀ j ∈ ({i,i+1,i+2} : Finset (Fin 5)), e.symm (t.1 i + t.2 j) ∈ A)
  simp only [map_add]

theorem main : H1 → H2 → type_of% @Green12.green_12 := by
  intro h₁ h₂ G _ _ _ A
  classical
  let e : G ≃+ Shrink.{0} G := Shrink.addEquiv.symm
  have h := structured_bound h₁ h₂ (A.map e.toEquiv.toEmbedding)
  rw [← tuple_filter_card_equiv e A, Finset.card_map, Fintype.card_shrink] at h
  exact h

end OMA.R_Green12_green_12_R1
