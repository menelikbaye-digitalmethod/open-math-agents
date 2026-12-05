import OMAStatements.S_oeis_a263626

-- Problem: A263626: Number of inequivalent self-complementary Seidel matrices of order n.
-- Upstream: formal-conjectures statements/oeis-a263626.lean:0 (declaration OMA.S_oeis_a263626.main)
-- Credit: @perturbedmuffin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof of Luschny's conjecture a(n) = sum_k (-1)^k A341941(n,k).

Graphs on `Fin n` are vectors over GF(2) indexed by the edges of the complete graph. Even graphs
form the cycle space W, switchings form the cut space C, and W and C are orthogonal complements:
a vector orthogonal to every triangle is a cut. Burnside's lemma, applied to signed permutations
acting on Seidel matrices (with the complement map) and to permutations acting on even graphs,
reduces both sides to the same sum over permutations, by a character-sum identity for each one.
-/


open Finset

namespace A263626


/-- Edges of the complete graph on `Fin n`. -/
abbrev E (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- Edge vectors over GF(2). -/
abbrev V (n : ℕ) := E n → ZMod 2

variable {n : ℕ}

lemma two_add (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

lemma ne0_eq_one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

lemma vtwo (x : V n) : x + x = 0 := funext fun e => two_add (x e)

/-- Permutations act on edges. -/
def permE (σ : Equiv.Perm (Fin n)) : E n ≃ E n where
  toFun e := ⟨e.1.map σ, by rw [Sym2.isDiag_map σ.injective]; exact e.2⟩
  invFun e := ⟨e.1.map σ.symm, by rw [Sym2.isDiag_map σ.symm.injective]; exact e.2⟩
  left_inv e := by
    apply Subtype.ext
    simp [Sym2.map_map]
  right_inv e := by
    apply Subtype.ext
    simp [Sym2.map_map]

lemma permE_apply (σ : Equiv.Perm (Fin n)) (e : E n) : ((permE σ e) : Sym2 (Fin n)) = e.1.map σ := rfl

/-- Permutations act on edge vectors. -/
def act (σ : Equiv.Perm (Fin n)) (x : V n) : V n := fun e => x ((permE σ).symm e)

/-- The standard pairing. -/
def dot (x y : V n) : ZMod 2 := ∑ e, x e * y e

/-- The character of GF(2). -/
def chi (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  fin_cases a <;> fin_cases b <;> rfl

lemma dot_add_right (z x y : V n) : dot z (x + y) = dot z x + dot z y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_add_left (z x y : V n) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_comm (x y : V n) : dot x y = dot y x := by
  simp [dot, mul_comm]

lemma dot_single_right (z : V n) (e0 : E n) : dot z (Pi.single e0 1) = z e0 := by
  simp [dot, Pi.single_apply]

lemma dot_single_left (z : V n) (e0 : E n) : dot (Pi.single e0 1) z = z e0 := by
  rw [dot_comm, dot_single_right]

lemma dot_zero_left (z : V n) : dot 0 z = 0 := by simp [dot]

/-- Orthogonality of characters. -/
lemma sum_chi_dot (z : V n) :
    ∑ x : V n, chi (dot z x) = if z = 0 then (Fintype.card (V n) : ℤ) else 0 := by
  split_ifs with hz
  · subst hz
    simp [dot_zero_left, chi, Finset.card_univ]
  · obtain ⟨e0, he0⟩ : ∃ e, z e ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (funext h)
    have h1 : z e0 = 1 := ne0_eq_one _ he0
    have key : ∑ x : V n, chi (dot z x) = ∑ x : V n, chi (dot z (x + Pi.single e0 1)) :=
      (Fintype.sum_equiv (Equiv.addRight (Pi.single e0 1)) _ _ (fun x => rfl)).symm
    have key2 : ∑ x : V n, chi (dot z (x + Pi.single e0 1)) = - ∑ x : V n, chi (dot z x) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [dot_add_right, dot_single_right, h1, chi_add]
      simp [chi]
    linarith

/-- The degree-parity (boundary) map. -/
def bd (x : V n) (v : Fin n) : ZMod 2 := ∑ e : E n, if v ∈ e.1 then x e else 0

lemma bd_add (x y : V n) : bd (x + y) = bd x + bd y := by
  funext v
  simp only [bd, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp

lemma bd_zero : bd (0 : V n) = 0 := by
  funext v
  simp [bd]

lemma bd_single (e0 : E n) (v : Fin n) :
    bd (Pi.single e0 (1 : ZMod 2)) v = if v ∈ e0.1 then 1 else 0 := by
  simp only [bd]
  rw [Finset.sum_eq_single e0]
  · simp
  · intro b _ hb
    simp [Pi.single_apply, hb]
  · simp

/-- The coboundary (switching) map. -/
def cob (u : Fin n → ZMod 2) : V n :=
  fun e => Sym2.lift ⟨fun i j => u i + u j, fun i j => add_comm _ _⟩ e.1

lemma cob_mk (u : Fin n → ZMod 2) (i j : Fin n) (h : ¬ (s(i, j) : Sym2 (Fin n)).IsDiag) :
    cob u ⟨s(i, j), h⟩ = u i + u j := rfl

lemma sum_mem_eq (f : Fin n → ZMod 2) (e : E n) :
    ∑ v, (if v ∈ e.1 then f v else 0) = Sym2.lift ⟨fun i j => f i + f j, fun i j => add_comm _ _⟩ e.1 := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h i j =>
    have hij : i ≠ j := by simpa using he
    simp only [Sym2.lift_mk, Sym2.mem_iff]
    have : ∀ v, (if v = i ∨ v = j then f v else 0) = (if v = i then f v else 0) + (if v = j then f v else 0) := by
      intro v
      by_cases h1 : v = i
      · subst h1; simp [hij]
      · by_cases h2 : v = j
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Adjointness of the boundary and coboundary maps. -/
lemma dot_cob (x : V n) (u : Fin n → ZMod 2) : dot x (cob u) = ∑ v, u v * bd x v := by
  have h1 : ∀ e : E n, cob u e = ∑ v, (if v ∈ e.1 then u v else 0) := by
    intro e
    rw [sum_mem_eq]
    rfl
  simp only [dot, h1, bd, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

lemma dot_cob_of_bd (x : V n) (hx : bd x = 0) (u : Fin n → ZMod 2) : dot x (cob u) = 0 := by
  rw [dot_cob, hx]
  simp

/-- The edge `ij`. -/
def edge (i j : Fin n) (h : i ≠ j) : E n := ⟨s(i, j), by simpa using h⟩

/-- A triangle. -/
def tri (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : V n :=
  Pi.single (edge a b hab) 1 + Pi.single (edge b c hbc) 1 + Pi.single (edge a c hac) 1

lemma bd_tri (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    bd (tri a b c hab hbc hac) = 0 := by
  funext v
  simp only [tri, bd_add, Pi.add_apply, bd_single, edge, Sym2.mem_iff, Pi.zero_apply]
  by_cases ha : v = a
  · subst ha
    simp [hab, hac]
    rfl
  · by_cases hb : v = b
    · subst hb
      simp [hab.symm, hbc]
      rfl
    · by_cases hc : v = c
      · subst hc
        simp [hbc.symm, hac.symm]
        rfl
      · simp [ha, hb, hc]

lemma dot_tri (y : V n) (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    dot (tri a b c hab hbc hac) y = y (edge a b hab) + y (edge b c hbc) + y (edge a c hac) := by
  simp [tri, dot_add_left, dot_single_left]

lemma zmod2_aux : ∀ a b c : ZMod 2, a + b + c = 0 → a + c = b := by decide

/-- Every vector orthogonal to all even vectors is a cut. -/
lemma perp_cut (y : V n) (hy : ∀ w : V n, bd w = 0 → dot w y = 0) : ∃ u, cob u = y := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨0, ?_⟩
    funext e
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | h i j => exact i.elim0
  · refine ⟨fun v => if h : v = ⟨0, hn⟩ then 0 else y (edge ⟨0, hn⟩ v (Ne.symm h)), ?_⟩
    funext e
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | h i j =>
      have hij : i ≠ j := by simpa using he
      rw [cob_mk]
      by_cases hi : i = ⟨0, hn⟩
      · subst hi
        have hj : j ≠ ⟨0, hn⟩ := fun h => hij h.symm
        simp only [dif_pos, dif_neg hj, zero_add]
        rfl
      · by_cases hj : j = ⟨0, hn⟩
        · subst hj
          simp only [dif_neg hi, dif_pos, add_zero]
          show y ⟨s(⟨0, hn⟩, i), _⟩ = y ⟨s(i, ⟨0, hn⟩), he⟩
          congr 1
          exact Subtype.ext Sym2.eq_swap
        · simp only [dif_neg hi, dif_neg hj]
          have h3 := hy _ (bd_tri ⟨0, hn⟩ i j (Ne.symm hi) hij (Ne.symm hj))
          rw [dot_tri] at h3
          exact zmod2_aux _ _ _ h3

/-- Even vectors (the cycle space). -/
def Wset (n : ℕ) : Finset (V n) := univ.filter (fun x => bd x = 0)

/-- Cuts (the cut space). -/
def Cset (n : ℕ) : Finset (V n) := univ.image cob

/-- The all-ones vector (the complete graph). -/
def J (n : ℕ) : V n := fun _ => 1

lemma mem_Wset (x : V n) : x ∈ Wset n ↔ bd x = 0 := by simp [Wset]

lemma mem_Cset (y : V n) : y ∈ Cset n ↔ ∃ u, cob u = y := by simp [Cset]

lemma sum_W_chi (y : V n) :
    ∑ w ∈ Wset n, chi (dot w y) = if y ∈ Cset n then ((Wset n).card : ℤ) else 0 := by
  split_ifs with hy
  · obtain ⟨u, rfl⟩ := (mem_Cset y).1 hy
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro w hw
    rw [dot_cob_of_bd w ((mem_Wset w).1 hw)]
    rfl
  · have : ∃ w0, bd w0 = 0 ∧ dot w0 y ≠ 0 := by
      by_contra h
      push Not at h
      exact hy ((mem_Cset y).2 (perp_cut y h))
    obtain ⟨w0, hw0, hd⟩ := this
    have h1 : dot w0 y = 1 := ne0_eq_one _ hd
    have key : ∑ w ∈ Wset n, chi (dot w y) = ∑ w ∈ Wset n, chi (dot (w + w0) y) := by
      refine Finset.sum_nbij' (fun w => w + w0) (fun w => w + w0) ?_ ?_ ?_ ?_ ?_
      · intro w hw
        simp only [mem_coe, mem_Wset] at hw ⊢
        rw [bd_add, hw, hw0, add_zero]
      · intro w hw
        simp only [mem_coe, mem_Wset] at hw ⊢
        rw [bd_add, hw, hw0, add_zero]
      · intro w _
        simp only [add_assoc, vtwo, add_zero]
      · intro w _
        simp only [add_assoc, vtwo, add_zero]
      · intro w _
        simp only [add_assoc, vtwo, add_zero]
    have key2 : ∑ w ∈ Wset n, chi (dot (w + w0) y) = - ∑ w ∈ Wset n, chi (dot w y) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro w _
      rw [dot_add_left, h1, chi_add]
      simp [chi]
    linarith

lemma zero_mem_Wset : (0 : V n) ∈ Wset n := by
  rw [mem_Wset, bd_zero]

lemma card_V_eq : (Fintype.card (V n) : ℤ) = (Wset n).card * (Cset n).card := by
  have h1 : ∑ y : V n, ∑ w ∈ Wset n, chi (dot w y) = ((Wset n).card : ℤ) * (Cset n).card := by
    simp only [sum_W_chi]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm, Finset.filter_univ_mem]
  have h2 : ∑ y : V n, ∑ w ∈ Wset n, chi (dot w y) = (Fintype.card (V n) : ℤ) := by
    rw [Finset.sum_comm]
    simp only [sum_chi_dot]
    rw [Finset.sum_ite_eq' (Wset n) 0]
    simp [zero_mem_Wset]
  rw [← h2, h1]

lemma permE_symm_inv (σ : Equiv.Perm (Fin n)) (e : E n) : (permE σ⁻¹).symm e = permE σ e := by
  apply Subtype.ext
  simp [permE, Equiv.Perm.inv_def]

lemma dot_act (σ : Equiv.Perm (Fin n)) (w x : V n) : dot w (act σ x) = dot (act σ⁻¹ w) x := by
  simp only [dot, act]
  conv_lhs => rw [← Equiv.sum_comp (permE σ)]
  apply Finset.sum_congr rfl
  intro e _
  simp [permE_symm_inv]

lemma act_act_inv (σ : Equiv.Perm (Fin n)) (w : V n) : act σ (act σ⁻¹ w) = w := by
  funext e
  simp only [act, permE_symm_inv, Equiv.apply_symm_apply]

lemma act_inv_act (σ : Equiv.Perm (Fin n)) (w : V n) : act σ⁻¹ (act σ w) = w := by
  have := act_act_inv σ⁻¹ w
  rwa [inv_inv] at this

lemma add_eq_zero_iff' (a b : V n) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = a + (b + b) := by rw [vtwo, add_zero]
      _ = (a + b) + b := by rw [add_assoc]
      _ = b := by rw [h, zero_add]
  · rintro rfl
    exact vtwo a

lemma fix_iff (σ : Equiv.Perm (Fin n)) (w : V n) : act σ⁻¹ w + w = 0 ↔ act σ w = w := by
  rw [add_eq_zero_iff']
  constructor
  · intro h
    calc act σ w = act σ (act σ⁻¹ w) := by rw [h]
      _ = w := act_act_inv σ w
  · intro h
    calc act σ⁻¹ w = act σ⁻¹ (act σ w) := by rw [h]
      _ = w := act_inv_act σ w

/-- The key identity for a single permutation. -/
lemma core (σ : Equiv.Perm (Fin n)) :
    ((univ.filter (fun x : V n => act σ x + x + J n ∈ Cset n)).card : ℤ) =
      (Cset n).card * ∑ w ∈ (Wset n).filter (fun w => act σ w = w), chi (dot w (J n)) := by
  have hW : (0 : ℤ) < (Wset n).card := by
    exact_mod_cast Finset.card_pos.2 ⟨0, zero_mem_Wset⟩
  have key : ((univ.filter (fun x : V n => act σ x + x + J n ∈ Cset n)).card : ℤ) * (Wset n).card
      = (Fintype.card (V n) : ℤ) *
          ∑ w ∈ (Wset n).filter (fun w => act σ w = w), chi (dot w (J n)) := by
    calc ((univ.filter (fun x : V n => act σ x + x + J n ∈ Cset n)).card : ℤ) * (Wset n).card
        = ∑ x : V n, (if act σ x + x + J n ∈ Cset n then ((Wset n).card : ℤ) else 0) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ x : V n, ∑ w ∈ Wset n, chi (dot w (act σ x + x + J n)) := by
          simp only [sum_W_chi]
      _ = ∑ w ∈ Wset n, chi (dot w (J n)) * ∑ x : V n, chi (dot (act σ⁻¹ w + w) x) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro w _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          simp only [dot_add_right, dot_add_left, dot_act, chi_add]
          ring
      _ = ∑ w ∈ Wset n, chi (dot w (J n)) *
            (if act σ⁻¹ w + w = 0 then (Fintype.card (V n) : ℤ) else 0) := by
          simp only [sum_chi_dot]
      _ = (Fintype.card (V n) : ℤ) *
            ∑ w ∈ (Wset n).filter (fun w => act σ w = w), chi (dot w (J n)) := by
          rw [Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro w _
          by_cases h : act σ w = w
          · rw [if_pos ((fix_iff σ w).2 h), if_pos h]
            ring
          · rw [if_neg (fun h' => h ((fix_iff σ w).1 h')), if_neg h]
            ring
  rw [card_V_eq] at key
  have h2 : ((univ.filter (fun x : V n => act σ x + x + J n ∈ Cset n)).card : ℤ) * (Wset n).card =
      ((Cset n).card * ∑ w ∈ (Wset n).filter (fun w => act σ w = w), chi (dot w (J n))) *
        (Wset n).card := by
    rw [key]
    ring
  exact mul_right_cancel₀ (ne_of_gt hW) h2



section Burnside

variable {G α : Type*} [Group G] [Fintype G] [MulAction G α]

open Classical in
lemma card_stab_eq (x : α) :
    ((univ.filter (fun g : G => g • x = x)).card : ℚ) * (MulAction.orbit G x).ncard =
      Fintype.card G := by
  have h := (MulAction.stabilizer G x).card_mul_index
  rw [MulAction.index_stabilizer, Nat.card_eq_fintype_card (α := G)] at h
  have hs : Nat.card (MulAction.stabilizer G x) = (univ.filter (fun g : G => g • x = x)).card := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight
      (fun g => MulAction.mem_stabilizer_iff (G := G) (a := x) (g := g)))]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hs] at h
  exact_mod_cast h

lemma orbit_ncard_pos (x : α) : 0 < (MulAction.orbit G x).ncard :=
  (Set.ncard_pos (Set.finite_range _)).2 ⟨x, MulAction.mem_orbit_self x⟩

open Classical in
/-- Burnside's lemma, for orbits inside an invariant finite set, counted as sets. -/
lemma burnside_set (P : Finset α) (hP : ∀ g : G, ∀ x ∈ P, g • x ∈ P) :
    (Fintype.card G : ℚ) * ({K : Set α | ∃ x ∈ P, K = MulAction.orbit G x}.ncard : ℚ) =
      ∑ g : G, ((P.filter (fun x => g • x = x)).card : ℚ) := by
  have hset : {K : Set α | ∃ x ∈ P, K = MulAction.orbit G x} =
      ↑(P.image (fun x => MulAction.orbit G x)) := by
    ext K
    simp [eq_comm]
  rw [hset, Set.ncard_coe_finset]
  have hR : ∑ g : G, ((P.filter (fun x => g • x = x)).card : ℚ) =
      ∑ x ∈ P, ((univ.filter (fun g : G => g • x = x)).card : ℚ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_comm
  rw [hR]
  have hstab : ∀ x : α, ((univ.filter (fun g : G => g • x = x)).card : ℚ) =
      Fintype.card G * ((MulAction.orbit G x).ncard : ℚ)⁻¹ := by
    intro x
    have h1 := card_stab_eq (G := G) x
    have h2 : ((MulAction.orbit G x).ncard : ℚ) ≠ 0 := by
      exact_mod_cast (orbit_ncard_pos (G := G) x).ne'
    rw [← h1, mul_assoc, mul_inv_cancel₀ h2, mul_one]
  simp only [hstab]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => MulAction.orbit G x)
    (t := P.image (fun x => MulAction.orbit G x)) (fun x hx => Finset.mem_image_of_mem _ hx)]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro K hK
  obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hK
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2])]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (P.filter (fun x => MulAction.orbit G x = MulAction.orbit G x0)).card =
      (MulAction.orbit G x0).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, MulAction.orbit_eq_iff]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨g, rfl⟩ := h
      exact hP g x0 hx0
  rw [hcard]
  have h2 : ((MulAction.orbit G x0).ncard : ℚ) ≠ 0 := by
    exact_mod_cast (orbit_ncard_pos (G := G) x0).ne'
  rw [Nat.cast_one, mul_inv_cancel₀ h2]

open Classical in
lemma card_eq_c (c : α → α) (x : α) :
    (univ.filter (fun g : G => g • x = c x)).card =
      if c x ∈ MulAction.orbit G x then (univ.filter (fun g : G => g • x = x)).card else 0 := by
  split_ifs with h
  · obtain ⟨h0, hh0⟩ := h
    apply Finset.card_nbij' (fun g => h0⁻¹ * g) (fun g => h0 * g)
    · intro g hg
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hg ⊢
      rw [mul_smul, hg, ← hh0, inv_smul_smul]
    · intro g hg
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hg ⊢
      rw [mul_smul, hg]
      exact hh0
    · intro g _
      simp [mul_assoc]
    · intro g _
      simp [mul_assoc]
  · rw [Finset.card_eq_zero]
    apply Finset.filter_eq_empty_iff.2
    intro g _ hg
    exact h ⟨g, hg⟩

open Classical in
/-- Burnside's lemma for the orbits that an equivariant map `c` sends to themselves. -/
lemma burnside_c (P0 : Finset α) (c : α → α) (hc : ∀ (g : G) x, g • c x = c (g • x))
    (hP0 : ∀ g : G, ∀ x ∈ P0, g • x ∈ P0) :
    (Fintype.card G : ℚ) *
      ({K : Set α | ∃ x ∈ P0.filter (fun x => c x ∈ MulAction.orbit G x),
          K = MulAction.orbit G x}.ncard : ℚ) =
      ∑ g : G, ((P0.filter (fun x => g • x = c x)).card : ℚ) := by
  rw [burnside_set]
  · have e1 : ∀ g : G, ((P0.filter (fun x => c x ∈ MulAction.orbit G x)).filter
        (fun x => g • x = x)).card = ∑ x ∈ P0, (if c x ∈ MulAction.orbit G x ∧ g • x = x then 1 else 0) := by
      intro g
      rw [Finset.filter_filter, Finset.card_filter]
    have e2 : ∀ g : G, (P0.filter (fun x => g • x = c x)).card =
        ∑ x ∈ P0, (if g • x = c x then 1 else 0) := fun g => Finset.card_filter _ _
    simp only [e1, e2, Nat.cast_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset G))]
    apply Finset.sum_congr rfl
    intro x _
    have h3 := card_eq_c (G := G) c x
    rw [Finset.card_filter, Finset.card_filter] at h3
    have h4 : ∑ g : G, ((if c x ∈ MulAction.orbit G x ∧ g • x = x then 1 else 0 : ℕ) : ℚ) =
        ((if c x ∈ MulAction.orbit G x then ∑ g : G, (if g • x = x then 1 else 0) else 0 : ℕ) : ℚ) := by
      split_ifs with hx
      · push_cast
        apply Finset.sum_congr rfl
        intro g _
        simp [hx]
      · simp [hx]
    rw [h4, ← h3]
    push_cast
    rfl
  · intro g x hx
    simp only [Finset.mem_filter] at hx ⊢
    refine ⟨hP0 g x hx.1, ?_⟩
    obtain ⟨h, hh⟩ := hx.2
    refine ⟨g * h * g⁻¹, ?_⟩
    show (g * h * g⁻¹) • g • x = c (g • x)
    rw [← hc, ← hh, mul_smul, inv_smul_smul, mul_smul]

end Burnside


/-! ### The signed permutation group -/

/-- Signed permutations of `Fin n`. -/
structure SP (n : ℕ) where
  eps : Fin n → ℤˣ
  perm : Equiv.Perm (Fin n)

lemma SP.ext' {a b : SP n} (h1 : a.eps = b.eps) (h2 : a.perm = b.perm) : a = b := by
  cases a
  cases b
  simp only at h1 h2
  subst h1
  subst h2
  rfl

instance : Mul (SP n) := ⟨fun a b => ⟨fun i => a.eps i * b.eps (a.perm⁻¹ i), a.perm * b.perm⟩⟩
instance : One (SP n) := ⟨⟨fun _ => 1, 1⟩⟩
instance : Inv (SP n) := ⟨fun a => ⟨fun i => (a.eps (a.perm i))⁻¹, a.perm⁻¹⟩⟩

lemma SP.mul_eps (a b : SP n) (i : Fin n) : (a * b).eps i = a.eps i * b.eps (a.perm⁻¹ i) := rfl
lemma SP.mul_perm (a b : SP n) : (a * b).perm = a.perm * b.perm := rfl
lemma SP.one_eps (i : Fin n) : (1 : SP n).eps i = 1 := rfl
lemma SP.one_perm : (1 : SP n).perm = 1 := rfl
lemma SP.inv_eps (a : SP n) (i : Fin n) : (a⁻¹).eps i = (a.eps (a.perm i))⁻¹ := rfl
lemma SP.inv_perm (a : SP n) : (a⁻¹).perm = a.perm⁻¹ := rfl

instance : Group (SP n) := Group.ofLeftAxioms
  (fun a b c => SP.ext' (funext fun i => by
      simp only [SP.mul_eps, SP.mul_perm, mul_inv_rev, Equiv.Perm.mul_apply, mul_assoc])
    (by simp only [SP.mul_perm, mul_assoc]))
  (fun a => SP.ext' (funext fun i => by simp [SP.mul_eps, SP.one_eps, SP.one_perm])
    (by simp [SP.mul_perm, SP.one_perm]))
  (fun a => SP.ext' (funext fun i => by
      simp [SP.mul_eps, SP.inv_eps, SP.inv_perm, SP.one_eps])
    (by simp [SP.mul_perm, SP.inv_perm, SP.one_perm]))

/-- Signed permutations as pairs. -/
def SP.equivProd : SP n ≃ (Fin n → ℤˣ) × Equiv.Perm (Fin n) where
  toFun a := (a.eps, a.perm)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (SP n) := Fintype.ofEquiv _ SP.equivProd.symm

lemma card_SP : Fintype.card (SP n) = 2 ^ n * n.factorial := by
  rw [Fintype.card_congr SP.equivProd, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm,
    Fintype.card_fin]
  rfl

/-- The action of signed permutations on matrices. -/
def spSmul (a : SP n) (T : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (a.eps i : ℤ) * (a.eps j : ℤ) * T (a.perm⁻¹ i) (a.perm⁻¹ j)

lemma spSmul_one (T : Matrix (Fin n) (Fin n) ℤ) : spSmul 1 T = T := by
  ext i j
  simp [spSmul, SP.one_eps, SP.one_perm]

lemma spSmul_mul (a b : SP n) (T : Matrix (Fin n) (Fin n) ℤ) :
    spSmul (a * b) T = spSmul a (spSmul b T) := by
  ext i j
  simp only [spSmul, Matrix.of_apply, SP.mul_eps, SP.mul_perm, mul_inv_rev, Equiv.Perm.mul_apply,
    Units.val_mul]
  ring

instance : MulAction (SP n) (Matrix (Fin n) (Fin n) ℤ) where
  smul := spSmul
  one_smul := spSmul_one
  mul_smul := spSmul_mul

lemma SP.smul_apply (a : SP n) (T : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    (a • T) i j = (a.eps i : ℤ) * (a.eps j : ℤ) * T (a.perm⁻¹ i) (a.perm⁻¹ j) := rfl

lemma SP.smul_neg (a : SP n) (T : Matrix (Fin n) (Fin n) ℤ) : a • (-T) = -(a • T) := by
  ext i j
  simp only [SP.smul_apply, Matrix.neg_apply]
  ring

/-! ### Seidel matrices as edge vectors -/

/-- The Seidel matrix of an edge vector (`-1` on edges, `1` on non-edges). -/
def Phi (x : V n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if h : i = j then 0 else (if x (edge i j h) = 1 then -1 else 1)

lemma edge_swap (i j : Fin n) (h : i ≠ j) : edge j i (Ne.symm h) = edge i j h :=
  Subtype.ext Sym2.eq_swap

lemma Phi_apply_ne (x : V n) (i j : Fin n) (h : i ≠ j) :
    Phi x i j = if x (edge i j h) = 1 then -1 else 1 := by
  simp [Phi, h]

lemma Phi_apply_self (x : V n) (i : Fin n) : Phi x i i = 0 := by
  simp [Phi]

lemma isSeidel_Phi (x : V n) : OMA.S_oeis_a263626.IsSeidel (Phi x) := by
  intro i j
  by_cases h : i = j
  · subst h
    simp [Phi_apply_self]
  · refine ⟨?_, fun h' => absurd h' h, fun _ => ?_⟩
    · rw [Phi_apply_ne x i j h, Phi_apply_ne x j i (Ne.symm h), edge_swap]
    · rw [Phi_apply_ne x i j h]
      split_ifs <;> simp

lemma ite_inj_aux : ∀ a b : ZMod 2,
    ((if a = 1 then (-1 : ℤ) else 1) = (if b = 1 then -1 else 1)) → a = b := by decide

lemma Phi_injective : Function.Injective (Phi (n := n)) := by
  intro x y hxy
  funext e
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h i j =>
    have hij : i ≠ j := by simpa using he
    have := congrFun (congrFun hxy i) j
    rw [Phi_apply_ne x i j hij, Phi_apply_ne y i j hij] at this
    exact ite_inj_aux _ _ this

lemma Phi_surj (S : Matrix (Fin n) (Fin n) ℤ) (hS : OMA.S_oeis_a263626.IsSeidel S) :
    ∃ x, Phi x = S := by
  refine ⟨fun e => Sym2.lift ⟨fun i j => if S i j = -1 ∧ S j i = -1 then 1 else 0,
    fun i j => by simp only [and_comm]⟩ e.1, ?_⟩
  ext i j
  by_cases h : i = j
  · subst h
    rw [Phi_apply_self]
    exact ((hS i i).2.1 rfl).symm
  · rw [Phi_apply_ne _ i j h]
    have hsym := (hS i j).1
    rcases (hS i j).2.2 h with h1 | h1
    · have : ¬ (S i j = -1 ∧ S j i = -1) := by rw [h1]; simp
      simp only [edge, Sym2.lift_mk, this, if_false]
      rw [h1]
      decide
    · have : S i j = -1 ∧ S j i = -1 := ⟨h1, by rw [← hsym, h1]⟩
      simp only [edge, Sym2.lift_mk, this, and_self, if_true]

/-- The switching vector of a sign vector. -/
def uOf (ε : Fin n → ℤˣ) : Fin n → ZMod 2 := fun i => if ε i = 1 then 0 else 1

lemma sign_aux (a b : ℤˣ) (t : ZMod 2) :
    (a : ℤ) * (b : ℤ) * (if t = 1 then -1 else 1) =
      if t + ((if a = 1 then 0 else 1 : ZMod 2) + (if b = 1 then 0 else 1)) = 1 then -1 else 1 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    fin_cases t <;> decide

lemma act_edge (σ : Equiv.Perm (Fin n)) (x : V n) (i j : Fin n) (h : i ≠ j) :
    act σ x (edge i j h) = x (edge (σ⁻¹ i) (σ⁻¹ j) (fun h' => h (σ⁻¹.injective h'))) := rfl

lemma Phi_smul (a : SP n) (x : V n) : a • Phi x = Phi (act a.perm x + cob (uOf a.eps)) := by
  ext i j
  rw [SP.smul_apply]
  by_cases h : i = j
  · subst h
    rw [Phi_apply_self, Phi_apply_self, mul_zero]
  · have h' : a.perm⁻¹ i ≠ a.perm⁻¹ j := fun h' => h (a.perm⁻¹.injective h')
    rw [Phi_apply_ne _ _ _ h', Phi_apply_ne _ _ _ h, Pi.add_apply, act_edge]
    rw [sign_aux]
    rfl

lemma neg_aux : ∀ t : ZMod 2, -(if t = 1 then (-1 : ℤ) else 1) = if t + 1 = 1 then -1 else 1 := by
  decide

lemma neg_Phi (x : V n) : -Phi x = Phi (x + J n) := by
  ext i j
  rw [Matrix.neg_apply]
  by_cases h : i = j
  · subst h
    rw [Phi_apply_self, Phi_apply_self, neg_zero]
  · rw [Phi_apply_ne _ _ _ h, Phi_apply_ne _ _ _ h, Pi.add_apply, neg_aux]
    rfl

open Classical in
/-- Seidel matrices, as a finset. -/
noncomputable def Seid (n : ℕ) : Finset (Matrix (Fin n) (Fin n) ℤ) := univ.image Phi

lemma mem_Seid (S : Matrix (Fin n) (Fin n) ℤ) : S ∈ Seid n ↔ OMA.S_oeis_a263626.IsSeidel S := by
  classical
  constructor
  · intro h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 h
    exact isSeidel_Phi x
  · intro h
    obtain ⟨x, rfl⟩ := Phi_surj S h
    exact Finset.mem_image_of_mem _ (Finset.mem_univ x)

lemma Seid_inv (a : SP n) (S : Matrix (Fin n) (Fin n) ℤ) (h : S ∈ Seid n) : a • S ∈ Seid n := by
  classical
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 h
  rw [Phi_smul]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma sequiv_iff (S T : Matrix (Fin n) (Fin n) ℤ) :
    OMA.S_oeis_a263626.SEquiv S T ↔ ∃ a : SP n, S = a • T := by
  constructor
  · rintro ⟨σ, ε, hε, h⟩
    refine ⟨⟨fun i => if ε i = 1 then 1 else -1, σ⁻¹⟩, ?_⟩
    ext i j
    rw [SP.smul_apply, h i j, inv_inv]
    have hu : ∀ i, ((if ε i = 1 then 1 else -1 : ℤˣ) : ℤ) = ε i := by
      intro i
      rcases hε i with h1 | h1 <;> simp [h1]
    simp only [hu]
  · rintro ⟨a, rfl⟩
    refine ⟨a.perm⁻¹, fun i => (a.eps i : ℤ), fun i => ?_, fun i j => ?_⟩
    · rcases Int.units_eq_one_or (a.eps i) with h1 | h1 <;> simp [h1]
    · rfl

lemma class_eq (S : Matrix (Fin n) (Fin n) ℤ) (hS : OMA.S_oeis_a263626.IsSeidel S) :
    {T | OMA.S_oeis_a263626.IsSeidel T ∧ OMA.S_oeis_a263626.SEquiv S T} =
      MulAction.orbit (SP n) S := by
  ext T
  simp only [Set.mem_ofPred_eq, sequiv_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨_, a, rfl⟩
    exact ⟨a⁻¹, inv_smul_smul a T⟩
  · rintro ⟨a, rfl⟩
    refine ⟨(mem_Seid _).1 (Seid_inv a S ((mem_Seid S).2 hS)), a⁻¹, (inv_smul_smul a S).symm⟩

lemma sc_iff (S : Matrix (Fin n) (Fin n) ℤ) :
    OMA.S_oeis_a263626.SEquiv S (-S) ↔ -S ∈ MulAction.orbit (SP n) S := by
  rw [sequiv_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨a, h⟩
    refine ⟨a, ?_⟩
    rw [SP.smul_neg] at h
    calc a • S = -(-(a • S)) := (neg_neg _).symm
      _ = -S := by rw [← h]
  · rintro ⟨a, h⟩
    refine ⟨a⁻¹, ?_⟩
    rw [← h, inv_smul_smul]

open Classical in
lemma a_eq_ncard (n : ℕ) :
    OMA.S_oeis_a263626.a n = {K : Set (Matrix (Fin n) (Fin n) ℤ) |
      ∃ S ∈ (Seid n).filter (fun S => -S ∈ MulAction.orbit (SP n) S),
        K = MulAction.orbit (SP n) S}.ncard := by
  unfold OMA.S_oeis_a263626.a
  congr 1
  ext K
  simp only [Set.mem_ofPred_eq, Finset.mem_filter, mem_Seid]
  constructor
  · rintro ⟨S, hS, hsc, rfl⟩
    exact ⟨S, ⟨hS, (sc_iff S).1 hsc⟩, class_eq S hS⟩
  · rintro ⟨S, ⟨hS, hsc⟩, rfl⟩
    exact ⟨S, hS, (sc_iff S).2 hsc, (class_eq S hS).symm⟩


/-! ### Counting self-complementary classes -/

open Classical in
lemma seidel_count (n : ℕ) :
    (Fintype.card (SP n) : ℚ) * (OMA.S_oeis_a263626.a n : ℚ) =
      ∑ a : SP n, ((univ.filter
        (fun x : V n => act a.perm x + cob (uOf a.eps) = x + J n)).card : ℚ) := by
  have hb := burnside_c (G := SP n) (Seid n) (fun S => -S) (fun a S => SP.smul_neg a S)
    (fun a S hS => Seid_inv a S hS)
  rw [a_eq_ncard, hb]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  have key : ∀ (inst : DecidablePred (fun S : Matrix (Fin n) (Fin n) ℤ => a • S = -S)),
      (@Finset.filter _ (fun S => a • S = -S) inst (Seid n)).card =
        (univ.filter (fun x : V n => act a.perm x + cob (uOf a.eps) = x + J n)).card := by
    intro inst
    rw [← Finset.card_image_of_injective _ Phi_injective]
    congr 1
    ext S
    simp only [Finset.mem_filter, Seid, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨x, rfl⟩, h⟩
      refine ⟨x, ?_, rfl⟩
      rw [Phi_smul, neg_Phi] at h
      exact Phi_injective h
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, rfl⟩, ?_⟩
      rw [Phi_smul, neg_Phi, hx]
  exact key _

lemma cob_add (u v : Fin n → ZMod 2) : cob (u + v) = cob u + cob v := by
  funext e
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h i j =>
    simp only [cob, Sym2.lift_mk, Pi.add_apply]
    ring

lemma cob_zero : cob (0 : Fin n → ZMod 2) = 0 := by
  funext e
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h i j => simp [cob]

open Classical in
/-- The size of the kernel of the coboundary map. -/
noncomputable def kerCard (n : ℕ) : ℕ := (univ.filter (fun u : Fin n → ZMod 2 => cob u = 0)).card

open Classical in
lemma fiber_card (y : V n) :
    (univ.filter (fun u : Fin n → ZMod 2 => cob u = y)).card =
      if y ∈ Cset n then kerCard n else 0 := by
  unfold kerCard
  split_ifs with hy
  · obtain ⟨u0, rfl⟩ := (mem_Cset y).1 hy
    apply Finset.card_nbij' (fun u => u + u0) (fun u => u + u0)
    · intro u hu
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hu ⊢
      rw [cob_add, hu, vtwo]
    · intro u hu
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hu ⊢
      rw [cob_add, hu, zero_add]
    · intro u _
      simp only
      rw [add_assoc, show u0 + u0 = 0 from funext fun i => two_add (u0 i), add_zero]
    · intro u _
      simp only
      rw [add_assoc, show u0 + u0 = 0 from funext fun i => two_add (u0 i), add_zero]
  · rw [Finset.card_eq_zero]
    apply Finset.filter_eq_empty_iff.2
    intro u _ hu
    exact hy ((mem_Cset y).2 ⟨u, hu⟩)

open Classical in
lemma kernel_mul_card (n : ℕ) : kerCard n * (Cset n).card = 2 ^ n := by
  have h := Finset.card_eq_sum_card_fiberwise (f := cob) (s := (univ : Finset (Fin n → ZMod 2)))
    (t := Cset n) (fun u _ => Finset.mem_image_of_mem _ (Finset.mem_univ u))
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  rw [h, Finset.sum_congr rfl (fun y hy => by
    rw [fiber_card, if_pos hy])]
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Sign vectors versus switching vectors. -/
lemma uOf_bijective : Function.Bijective (uOf (n := n)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun u i => if u i = 0 then 1 else -1, ?_, ?_⟩
  · intro ε
    funext i
    simp only [uOf]
    rcases Int.units_eq_one_or (ε i) with h | h
    · simp [h]
    · simp [h]
  · intro u
    funext i
    simp only [uOf]
    have : ∀ t : ZMod 2, (if (if t = 0 then (1 : ℤˣ) else -1) = 1 then (0 : ZMod 2) else 1) = t := by
      decide
    exact this (u i)

lemma add_eq_iff_aux (p q r s : V n) : p + q = r + s ↔ q = p + r + s := by
  constructor
  · intro h
    calc q = (p + p) + q := by rw [vtwo, zero_add]
      _ = p + (p + q) := by rw [add_assoc]
      _ = p + (r + s) := by rw [h]
      _ = p + r + s := by rw [add_assoc]
  · intro h
    rw [h]
    calc p + (p + r + s) = (p + p) + r + s := by abel
      _ = r + s := by rw [vtwo, zero_add]

open Classical in
lemma sum_over_signs (σ : Equiv.Perm (Fin n)) :
    ∑ ε : Fin n → ℤˣ, ((univ.filter
        (fun x : V n => act σ x + cob (uOf ε) = x + J n)).card : ℚ) =
      2 ^ n * ∑ w ∈ (Wset n).filter (fun w => act σ w = w), (chi (dot w (J n)) : ℚ) := by
  have h1 : ∀ ε : Fin n → ℤˣ, (univ.filter (fun x : V n => act σ x + cob (uOf ε) = x + J n)).card =
      ∑ x : V n, (if cob (uOf ε) = act σ x + x + J n then 1 else 0) := by
    intro ε
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro x _
    simp only [add_eq_iff_aux]
  simp only [h1, Nat.cast_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ x : V n, ∑ ε : Fin n → ℤˣ,
      (((if cob (uOf ε) = act σ x + x + J n then 1 else 0 : ℕ)) : ℚ) =
        ((univ.filter (fun u : Fin n → ZMod 2 => cob u = act σ x + x + J n)).card : ℚ) := by
    intro x
    rw [Finset.card_filter, Nat.cast_sum]
    exact Fintype.sum_bijective uOf uOf_bijective _ _ (fun ε => rfl)
  simp only [h2, fiber_card]
  have h3 : ∑ x : V n, (((if act σ x + x + J n ∈ Cset n then kerCard n else 0 : ℕ)) : ℚ) =
      (kerCard n : ℚ) * ((univ.filter (fun x : V n => act σ x + x + J n ∈ Cset n)).card : ℚ) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp
  rw [h3]
  have hcore := core σ
  have hcore' : ((univ.filter (fun x : V n => act σ x + x + J n ∈ Cset n)).card : ℚ) =
      ((Cset n).card : ℚ) * ∑ w ∈ (Wset n).filter (fun w => act σ w = w), (chi (dot w (J n)) : ℚ) := by
    exact_mod_cast hcore
  rw [hcore', ← mul_assoc]
  congr 1
  exact_mod_cast kernel_mul_card n

open Classical in
lemma seidel_main (n : ℕ) :
    ((n.factorial : ℚ)) * (OMA.S_oeis_a263626.a n : ℚ) =
      ∑ σ : Equiv.Perm (Fin n), ∑ w ∈ (Wset n).filter (fun w => act σ w = w),
        (chi (dot w (J n)) : ℚ) := by
  have h := seidel_count n
  rw [card_SP] at h
  have h2 : ∑ a : SP n, ((univ.filter
        (fun x : V n => act a.perm x + cob (uOf a.eps) = x + J n)).card : ℚ) =
      ∑ p : (Fin n → ℤˣ) × Equiv.Perm (Fin n), ((univ.filter
        (fun x : V n => act p.2 x + cob (uOf p.1) = x + J n)).card : ℚ) :=
    Fintype.sum_equiv SP.equivProd _ _ (fun a => rfl)
  rw [h2, Fintype.sum_prod_type, Finset.sum_comm] at h
  simp only [sum_over_signs] at h
  rw [← Finset.mul_sum] at h
  have h2n : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have h3 : ((2 : ℚ) ^ n) * ((n.factorial : ℚ) * (OMA.S_oeis_a263626.a n : ℚ)) =
      (2 : ℚ) ^ n * ∑ σ : Equiv.Perm (Fin n), ∑ w ∈ (Wset n).filter (fun w => act σ w = w),
        (chi (dot w (J n)) : ℚ) := by
    rw [← h]
    push_cast
    ring
  exact mul_left_cancel₀ h2n h3


/-! ### Even graphs -/

lemma ne0_eq_one' : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide

/-- Permutations act on graphs. -/
def gSmul (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  G.comap σ.symm

lemma gSmul_adj (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) (u v : Fin n) :
    (gSmul σ G).Adj u v ↔ G.Adj (σ.symm u) (σ.symm v) := Iff.rfl

lemma gSmul_one (G : SimpleGraph (Fin n)) : gSmul 1 G = G := by
  ext u v
  exact Iff.rfl

lemma gSmul_mul (σ τ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    gSmul (σ * τ) G = gSmul σ (gSmul τ G) := by
  ext u v
  simp only [gSmul_adj, Equiv.Perm.mul_def, Equiv.symm_trans_apply]

instance : MulAction (Equiv.Perm (Fin n)) (SimpleGraph (Fin n)) where
  smul := gSmul
  one_smul := gSmul_one
  mul_smul := gSmul_mul

lemma perm_smul_adj (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) (u v : Fin n) :
    (σ • G).Adj u v ↔ G.Adj (σ.symm u) (σ.symm v) := Iff.rfl

lemma iso_class_eq (G : SimpleGraph (Fin n)) :
    {H | Nonempty (G ≃g H)} = MulAction.orbit (Equiv.Perm (Fin n)) G := by
  ext H
  simp only [Set.mem_ofPred_eq, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨f⟩
    refine ⟨f.toEquiv, ?_⟩
    ext u v
    rw [perm_smul_adj]
    have hf : ∀ a b, H.Adj (f.toEquiv a) (f.toEquiv b) ↔ G.Adj a b := fun a b => f.map_adj_iff
    rw [← hf, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · rintro ⟨σ, rfl⟩
    refine ⟨⟨σ, fun {a b} => ?_⟩⟩
    show G.Adj (σ.symm (σ a)) (σ.symm (σ b)) ↔ G.Adj a b
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

open Classical in
/-- The edge vector of a graph. -/
noncomputable def iota (G : SimpleGraph (Fin n)) : V n := fun e => if e.1 ∈ G.edgeSet then 1 else 0

open Classical in
lemma iota_edge (G : SimpleGraph (Fin n)) (i j : Fin n) (h : i ≠ j) :
    iota G (edge i j h) = if G.Adj i j then 1 else 0 := by
  classical
  exact if_congr (SimpleGraph.mem_edgeSet G) rfl rfl

lemma iota_injective : Function.Injective (iota (n := n)) := by
  classical
  intro G H h
  ext u v
  by_cases huv : u = v
  · subst huv
    simp
  · have := congrFun h (edge u v huv)
    rw [iota_edge, iota_edge] at this
    by_cases hG : G.Adj u v <;> by_cases hH : H.Adj u v <;> simp_all

lemma iota_surjective : Function.Surjective (iota (n := n)) := by
  classical
  intro x
  refine ⟨{ Adj := fun u v => ∃ h : u ≠ v, x (edge u v h) = 1,
            symm := ⟨fun u v huv => ⟨Ne.symm huv.1, by rw [edge_swap]; exact huv.2⟩⟩,
            loopless := ⟨fun u huu => huu.1 rfl⟩ }, ?_⟩
  funext e
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h i j =>
    have hij : i ≠ j := by simpa using he
    show iota _ (edge i j hij) = x (edge i j hij)
    rw [iota_edge]
    by_cases hx : x (edge i j hij) = 1
    · rw [if_pos ⟨hij, hx⟩, hx]
    · rw [if_neg (fun ⟨h', hx'⟩ => hx hx')]
      exact (ne0_eq_one' _ hx).symm

lemma iota_bijective : Function.Bijective (iota (n := n)) := ⟨iota_injective, iota_surjective⟩

lemma mem_edgeSet_smul (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ (σ • G).edgeSet ↔ e.map σ.symm ∈ G.edgeSet := by
  induction e using Sym2.ind with
  | h i j =>
    rw [SimpleGraph.mem_edgeSet, Sym2.map_mk, SimpleGraph.mem_edgeSet, perm_smul_adj]

lemma iota_act (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    iota (σ • G) = act σ (iota G) := by
  classical
  funext e
  exact if_congr (mem_edgeSet_smul σ G e.1) rfl rfl

open Classical in
lemma card_edges (G : SimpleGraph (Fin n)) :
    (univ.filter (fun e : E n => e.1 ∈ G.edgeSet)).card = G.edgeSet.ncard := by
  classical
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext e
  simp only [Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e', h, rfl⟩
    exact h
  · intro h
    exact ⟨⟨e, G.not_isDiag_of_mem_edgeSet h⟩, h, rfl⟩

open Classical in
lemma card_inc (G : SimpleGraph (Fin n)) (v : Fin n) :
    (univ.filter (fun e : E n => v ∈ e.1 ∧ e.1 ∈ G.edgeSet)).card = (G.neighborSet v).ncard := by
  classical
  rw [← Nat.card_coe_set_eq (G.neighborSet v),
    ← Nat.card_congr (G.incidenceSetEquivNeighborSet v), Nat.card_coe_set_eq]
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext e
  simp only [Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
    SimpleGraph.incidenceSet]
  constructor
  · rintro ⟨e', ⟨h1, h2⟩, rfl⟩
    exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩
    exact ⟨⟨e, G.not_isDiag_of_mem_edgeSet h2⟩, ⟨h1, h2⟩, rfl⟩

lemma bd_iota (G : SimpleGraph (Fin n)) (v : Fin n) :
    bd (iota G) v = ((G.neighborSet v).ncard : ZMod 2) := by
  classical
  rw [← card_inc, ← Finset.sum_boole]
  simp only [bd]
  apply Finset.sum_congr rfl
  intro e _
  simp only [iota]
  by_cases h1 : v ∈ e.1 <;> by_cases h2 : e.1 ∈ G.edgeSet <;> simp [h1, h2]

lemma even_iff_bd (G : SimpleGraph (Fin n)) :
    (∀ v, Even (G.neighborSet v).ncard) ↔ bd (iota G) = 0 := by
  rw [funext_iff]
  simp only [bd_iota, Pi.zero_apply, ZMod.natCast_eq_zero_iff_even]

lemma chi_natCast (k : ℕ) : chi (k : ZMod 2) = (-1 : ℤ) ^ k := by
  rcases Nat.even_or_odd k with h | h
  · rw [(ZMod.natCast_eq_zero_iff_even).2 h, h.neg_one_pow]
    rfl
  · have : (k : ZMod 2) ≠ 0 := fun h' =>
      (Nat.not_even_iff_odd.2 h) (ZMod.natCast_eq_zero_iff_even.1 h')
    simp [chi, this, h.neg_one_pow]

lemma dot_iota_J (G : SimpleGraph (Fin n)) :
    dot (iota G) (J n) = ((G.edgeSet.ncard : ℕ) : ZMod 2) := by
  classical
  rw [← card_edges, ← Finset.sum_boole]
  simp only [dot, J, mul_one, iota]

lemma bd_act (σ : Equiv.Perm (Fin n)) (x : V n) (v : Fin n) : bd (act σ x) v = bd x (σ⁻¹ v) := by
  simp only [bd, act]
  rw [← Equiv.sum_comp (permE σ)]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Equiv.symm_apply_apply]
  apply if_congr _ rfl rfl
  rw [permE_apply, Sym2.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa [Equiv.Perm.inv_def] using ha
  · intro h
    exact ⟨σ⁻¹ v, h, by simp [Equiv.Perm.inv_def]⟩

lemma even_smul_iff (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    (∀ v, Even ((σ • G).neighborSet v).ncard) ↔ (∀ v, Even (G.neighborSet v).ncard) := by
  rw [even_iff_bd, even_iff_bd, iota_act, funext_iff, funext_iff]
  simp only [bd_act, Pi.zero_apply]
  constructor
  · intro h v
    have := h (σ v)
    simpa [Equiv.Perm.inv_def] using this
  · intro h v
    exact h _

lemma edges_smul (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    (σ • G).edgeSet.ncard = G.edgeSet.ncard := by
  classical
  rw [← card_edges, ← card_edges]
  apply Finset.card_nbij' (fun e => (permE σ).symm e) (fun e => permE σ e)
  · intro e he
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at he ⊢
    rw [mem_edgeSet_smul] at he
    exact he
  · intro e he
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at he ⊢
    rw [mem_edgeSet_smul, permE_apply, Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id]
    exact he
  · intro e _
    simp
  · intro e _
    simp

open Classical in
/-- Even graphs with `k` edges. -/
noncomputable def Pk (n k : ℕ) : Finset (SimpleGraph (Fin n)) :=
  univ.filter (fun G => (∀ v, Even (G.neighborSet v).ncard) ∧ G.edgeSet.ncard = k)

lemma Pk_inv (k : ℕ) (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) (h : G ∈ Pk n k) :
    σ • G ∈ Pk n k := by
  classical
  simp only [Pk, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  exact ⟨(even_smul_iff σ G).2 h.1, by rw [edges_smul]; exact h.2⟩

open Classical in
lemma T_eq (n k : ℕ) :
    OMA.S_oeis_a263626.T n k = {K : Set (SimpleGraph (Fin n)) |
      ∃ G ∈ Pk n k, K = MulAction.orbit (Equiv.Perm (Fin n)) G}.ncard := by
  unfold OMA.S_oeis_a263626.T
  congr 1
  ext K
  simp only [Set.mem_ofPred_eq, Pk, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨G, h1, h2, rfl⟩
    exact ⟨G, ⟨h1, h2⟩, iso_class_eq G⟩
  · rintro ⟨G, ⟨h1, h2⟩, rfl⟩
    exact ⟨G, h1, h2, (iso_class_eq G).symm⟩

lemma edges_le (G : SimpleGraph (Fin n)) : G.edgeSet.ncard ≤ n * (n - 1) / 2 := by
  classical
  rw [← card_edges, ← Nat.choose_two_right]
  calc (univ.filter (fun e : E n => e.1 ∈ G.edgeSet)).card ≤ (univ : Finset (E n)).card :=
        Finset.card_filter_le _ _
    _ = n.choose 2 := by
        rw [Finset.card_univ, Sym2.card_subtype_not_diag, Fintype.card_fin]

open Classical in
/-- Even graphs fixed by `σ`. -/
noncomputable def Sfix (σ : Equiv.Perm (Fin n)) : Finset (SimpleGraph (Fin n)) :=
  univ.filter (fun G => (∀ v, Even (G.neighborSet v).ncard) ∧ σ • G = G)

lemma mem_Sfix (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    G ∈ Sfix σ ↔ (∀ v, Even (G.neighborSet v).ncard) ∧ σ • G = G := by
  classical
  unfold Sfix
  rw [Finset.mem_filter]
  simp

lemma mem_Pk (k : ℕ) (G : SimpleGraph (Fin n)) :
    G ∈ Pk n k ↔ (∀ v, Even (G.neighborSet v).ncard) ∧ G.edgeSet.ncard = k := by
  classical
  unfold Pk
  rw [Finset.mem_filter]
  simp

open Classical in
lemma graph_fixed (σ : Equiv.Perm (Fin n)) :
    ∑ k ∈ range (n * (n - 1) / 2 + 1), (-1 : ℚ) ^ k * ((Pk n k).filter (fun G => σ • G = G)).card =
      ∑ w ∈ (Wset n).filter (fun w => act σ w = w), (chi (dot w (J n)) : ℚ) := by
  have h2 : ∑ k ∈ range (n * (n - 1) / 2 + 1),
      (-1 : ℚ) ^ k * ((Pk n k).filter (fun G => σ • G = G)).card =
      ∑ G ∈ Sfix σ, (-1 : ℚ) ^ G.edgeSet.ncard := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Sfix σ) (t := range (n * (n - 1) / 2 + 1))
      (g := fun G : SimpleGraph (Fin n) => G.edgeSet.ncard)
      (fun G _ => Finset.mem_range.2 (Nat.lt_succ_of_le (edges_le G)))
      (fun G => (-1 : ℚ) ^ G.edgeSet.ncard)]
    apply Finset.sum_congr rfl
    intro k _
    have h1 : ((Pk n k).filter (fun G => σ • G = G)) =
        (Sfix σ).filter (fun G => G.edgeSet.ncard = k) := by
      ext G
      simp only [Finset.mem_filter, mem_Pk, mem_Sfix]
      tauto
    rw [h1, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro G hG
    rw [(Finset.mem_filter.1 hG).2]
    simp
  rw [h2]
  have hfix : ∀ G : SimpleGraph (Fin n), σ • G = G ↔ act σ (iota G) = iota G := by
    intro G
    rw [← iota_act]
    exact iota_injective.eq_iff.symm
  apply Finset.sum_nbij' iota (Function.surjInv iota_surjective)
  · intro G hG
    rw [mem_Sfix] at hG
    rw [Finset.mem_filter, mem_Wset]
    exact ⟨(even_iff_bd G).1 hG.1, (hfix G).1 hG.2⟩
  · intro w hw
    rw [Finset.mem_filter, mem_Wset] at hw
    rw [mem_Sfix]
    have hw' := Function.surjInv_eq iota_surjective w
    exact ⟨(even_iff_bd _).2 (by rw [hw']; exact hw.1), (hfix _).2 (by rw [hw']; exact hw.2)⟩
  · intro G _
    exact iota_injective (Function.surjInv_eq iota_surjective (iota G))
  · intro w _
    exact Function.surjInv_eq iota_surjective w
  · intro G _
    rw [dot_iota_J, chi_natCast]
    push_cast
    rfl

open Classical in
lemma graph_main (n : ℕ) :
    (n.factorial : ℚ) * ∑ k ∈ range (n * (n - 1) / 2 + 1),
        (-1 : ℚ) ^ k * (OMA.S_oeis_a263626.T n k : ℚ) =
      ∑ σ : Equiv.Perm (Fin n), ∑ w ∈ (Wset n).filter (fun w => act σ w = w),
        (chi (dot w (J n)) : ℚ) := by
  have hb : ∀ k, (n.factorial : ℚ) * (OMA.S_oeis_a263626.T n k : ℚ) =
      ∑ σ : Equiv.Perm (Fin n), (((Pk n k).filter (fun G => σ • G = G)).card : ℚ) := by
    intro k
    rw [T_eq]
    have := burnside_set (G := Equiv.Perm (Fin n)) (Pk n k) (fun σ G hG => Pk_inv k σ G hG)
    rw [Fintype.card_perm, Fintype.card_fin] at this
    rw [this]
  calc (n.factorial : ℚ) * ∑ k ∈ range (n * (n - 1) / 2 + 1),
        (-1 : ℚ) ^ k * (OMA.S_oeis_a263626.T n k : ℚ)
      = ∑ k ∈ range (n * (n - 1) / 2 + 1),
          (-1 : ℚ) ^ k * ((n.factorial : ℚ) * (OMA.S_oeis_a263626.T n k : ℚ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
    _ = ∑ k ∈ range (n * (n - 1) / 2 + 1), (-1 : ℚ) ^ k *
          ∑ σ : Equiv.Perm (Fin n), (((Pk n k).filter (fun G => σ • G = G)).card : ℚ) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hb k]
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ k ∈ range (n * (n - 1) / 2 + 1),
          (-1 : ℚ) ^ k * (((Pk n k).filter (fun G => σ • G = G)).card : ℚ) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = _ := by
        apply Finset.sum_congr rfl
        intro σ _
        exact graph_fixed σ

theorem final (n : ℕ) :
    (OMA.S_oeis_a263626.a n : ℤ) =
      ∑ k ∈ Finset.range (n * (n - 1) / 2 + 1), (-1) ^ k * (OMA.S_oeis_a263626.T n k : ℤ) := by
  have h1 := seidel_main n
  have h2 := graph_main n
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h3 : (OMA.S_oeis_a263626.a n : ℚ) =
      ∑ k ∈ range (n * (n - 1) / 2 + 1), (-1 : ℚ) ^ k * (OMA.S_oeis_a263626.T n k : ℚ) :=
    mul_left_cancel₀ hf (h1.trans h2.symm)
  exact_mod_cast h3



end A263626

theorem OMA.solution : type_of% @OMA.S_oeis_a263626.main := by
  intro n _
  exact A263626.final n
