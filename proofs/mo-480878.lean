import OMAStatements.S_mo_480878

open OMA.S_mo_480878 Polynomial

namespace OMA.P_mo_480878

section GraphBasics

private lemma edge_not_isDiag {n : ℕ} {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)}
    (he : e ∈ edges G) : ¬ e.IsDiag := by
  classical
  have hmem : e ∈ G.edgeSet := by
    simpa [edges] using he
  exact G.not_isDiag_of_mem_edgeSet hmem

private lemma card_filter_mem_edge {n : ℕ} {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) :
    (Finset.univ.filter fun v : Fin n => v ∈ e).card = 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa using he
    have hset : (Finset.univ.filter fun w : Fin n => w ∈ s(u, v)) = {u, v} := by
      ext w
      simp [Sym2.mem_iff]
    rw [hset, Finset.card_pair huv]

private lemma sum_incidentCount {n : ℕ} {G : SimpleGraph (Fin n)}
    {F : Finset (Sym2 (Fin n))} (hF : F ⊆ edges G) :
    ∑ v : Fin n, incidentCount F v = 2 * F.card := by
  calc ∑ v : Fin n, incidentCount F v
      = ∑ v : Fin n, ∑ e ∈ F, (if v ∈ e then (1 : ℕ) else 0) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          unfold incidentCount
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ e ∈ F, ∑ v : Fin n, (if v ∈ e then (1 : ℕ) else 0) := Finset.sum_comm
    _ = ∑ e ∈ F, (Finset.univ.filter fun v : Fin n => v ∈ e).card := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ _e ∈ F, 2 := Finset.sum_congr rfl fun e he => card_filter_mem_edge (edge_not_isDiag (hF he))
    _ = 2 * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_edges_eq_of_cubic {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hG : ∀ v, incidentCount (edges G) v = 3)
    (hH : ∀ v, incidentCount (edges H) v = 3) :
    (edges G).card = (edges H).card := by
  have h1 : 2 * (edges G).card = 3 * n := by
    rw [← sum_incidentCount (Finset.Subset.refl _)]
    simp [hG, mul_comm]
  have h2 : 2 * (edges H).card = 3 * n := by
    rw [← sum_incidentCount (Finset.Subset.refl _)]
    simp [hH, mul_comm]
  omega

end GraphBasics

section VanDerWaerden

private def spin (b : Bool) : ℤ :=
  if b then -1 else 1

private noncomputable def edgeSpin {n : ℕ} (σ : Fin n → Bool) (e : Sym2 (Fin n)) : ℤ := by
  classical
  exact if crosses σ e then -1 else 1

private lemma edgeSpin_mk {n : ℕ} (σ : Fin n → Bool) (u v : Fin n) :
    edgeSpin σ s(u, v) = spin (σ u) * spin (σ v) := by
  classical
  cases hu : σ u <;> cases hv : σ v <;> simp [edgeSpin, crosses, spin, hu, hv]

private lemma prod_edgeSpin_eq {n : ℕ} {G : SimpleGraph (Fin n)}
    (σ : Fin n → Bool) {F : Finset (Sym2 (Fin n))} (hF : F ⊆ edges G) :
    ∏ e ∈ F, edgeSpin σ e = ∏ v : Fin n, (spin (σ v)) ^ (incidentCount F v) := by
  have hedge : ∀ e ∈ F, edgeSpin σ e = ∏ v : Fin n, (if v ∈ e then spin (σ v) else 1) := by
    intro e he
    have hnd : ¬ e.IsDiag := edge_not_isDiag (hF he)
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa using hnd
      rw [edgeSpin_mk]
      have hset : (Finset.univ.filter fun w : Fin n => w ∈ s(u, v)) = {u, v} := by
        ext w
        simp [Sym2.mem_iff]
      rw [← Finset.prod_filter, hset, Finset.prod_pair huv]
  calc ∏ e ∈ F, edgeSpin σ e
      = ∏ e ∈ F, ∏ v : Fin n, (if v ∈ e then spin (σ v) else 1) :=
          Finset.prod_congr rfl hedge
    _ = ∏ v : Fin n, ∏ e ∈ F, (if v ∈ e then spin (σ v) else 1) := Finset.prod_comm
    _ = ∏ v : Fin n, (spin (σ v)) ^ (incidentCount F v) := by
          refine Finset.prod_congr rfl fun v _ => ?_
          rw [← Finset.prod_filter, Finset.prod_const]
          rfl

private noncomputable def evenPoly {n : ℕ} (G : SimpleGraph (Fin n)) : Polynomial ℤ := by
  classical
  exact ∑ F ∈ (edges G).powerset.filter (fun F => ∀ v, Even (incidentCount F v)),
    (X : Polynomial ℤ) ^ F.card

private lemma sum_prod_edgeSpin {n : ℕ} {G : SimpleGraph (Fin n)}
    {F : Finset (Sym2 (Fin n))} (hF : F ⊆ edges G) :
    (∑ σ : Fin n → Bool, ∏ e ∈ F, edgeSpin σ e) =
      if ∀ v, Even (incidentCount F v) then (2 : ℤ) ^ n else 0 := by
  have h1 : (∑ σ : Fin n → Bool, ∏ e ∈ F, edgeSpin σ e) =
      ∑ σ : Fin n → Bool, ∏ v : Fin n, (spin (σ v)) ^ (incidentCount F v) :=
    Finset.sum_congr rfl fun σ _ => prod_edgeSpin_eq σ hF
  have h2 : (∑ σ : Fin n → Bool, ∏ v : Fin n, (spin (σ v)) ^ (incidentCount F v)) =
      ∏ v : Fin n, ∑ b : Bool, (spin b) ^ (incidentCount F v) :=
    (Fintype.prod_sum (fun v b => (spin b) ^ (incidentCount F v))).symm
  have h3 : (∏ v : Fin n, ∑ b : Bool, (spin b) ^ (incidentCount F v)) =
      ∏ v : Fin n, (if Even (incidentCount F v) then (2 : ℤ) else 0) := by
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Fintype.sum_bool]
    simp only [spin, ↓reduceIte, Bool.false_eq_true, one_pow]
    by_cases hev : Even (incidentCount F v)
    · simp [hev]
    · have hodd : Odd (incidentCount F v) := Nat.not_even_iff_odd.mp hev
      simp [hev, Odd.neg_one_pow hodd]
  rw [h1, h2, h3]
  by_cases hall : ∀ v, Even (incidentCount F v)
  · simp [hall]
  · simp only [hall, ↓reduceIte]
    push Not at hall
    rcases hall with ⟨v, hv⟩
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

open Classical in
private lemma prod_one_add_edgeSpin_eq_cut {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Fin n → Bool) :
    (∏ e ∈ edges G, ((1 : Polynomial ℤ) + C (edgeSpin σ e) * X)) =
      (1 - X) ^ ((edges G).filter (crosses σ)).card *
      (1 + X) ^ ((edges G).card - ((edges G).filter (crosses σ)).card) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (edges G) (crosses σ)]
  have h1 : (∏ e ∈ (edges G).filter (crosses σ), ((1 : Polynomial ℤ) + C (edgeSpin σ e) * X)) =
      (1 - X) ^ ((edges G).filter (crosses σ)).card := by
    calc (∏ e ∈ (edges G).filter (crosses σ), ((1 : Polynomial ℤ) + C (edgeSpin σ e) * X))
        = ∏ _e ∈ (edges G).filter (crosses σ), (1 - X) := by
            refine Finset.prod_congr rfl fun e he => ?_
            have hc : crosses σ e := (Finset.mem_filter.mp he).2
            simp [edgeSpin, hc, sub_eq_add_neg]
      _ = (1 - X) ^ ((edges G).filter (crosses σ)).card := Finset.prod_const _
  have h2 : (∏ e ∈ (edges G).filter (fun e => ¬ crosses σ e),
        ((1 : Polynomial ℤ) + C (edgeSpin σ e) * X)) =
      (1 + X) ^ ((edges G).card - ((edges G).filter (crosses σ)).card) := by
    have hsum : ((edges G).filter (crosses σ)).card +
        ((edges G).filter (fun e => ¬ crosses σ e)).card = (edges G).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
        Finset.filter_union_filter_not_eq]
    have hcard : ((edges G).filter (fun e => ¬ crosses σ e)).card =
        (edges G).card - ((edges G).filter (crosses σ)).card := by omega
    calc (∏ e ∈ (edges G).filter (fun e => ¬ crosses σ e),
            ((1 : Polynomial ℤ) + C (edgeSpin σ e) * X))
        = ∏ _e ∈ (edges G).filter (fun e => ¬ crosses σ e), (1 + X) := by
            refine Finset.prod_congr rfl fun e he => ?_
            have hc : ¬ crosses σ e := (Finset.mem_filter.mp he).2
            simp [edgeSpin, hc]
      _ = (1 + X) ^ ((edges G).filter (fun e => ¬ crosses σ e)).card := Finset.prod_const _
      _ = (1 + X) ^ ((edges G).card - ((edges G).filter (crosses σ)).card) := by rw [hcard]
  rw [h1, h2]

private lemma van_der_waerden {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∑ k ∈ Finset.range ((edges G).card + 1),
      (cutCount G k : Polynomial ℤ) * (1 - X) ^ k * (1 + X) ^ ((edges G).card - k)) =
    C ((2 : ℤ) ^ n) * evenPoly G := by
  classical
  have hL : (∑ σ : Fin n → Bool, ∏ e ∈ edges G, ((1 : Polynomial ℤ) + C (edgeSpin σ e) * X)) =
      ∑ k ∈ Finset.range ((edges G).card + 1),
        (cutCount G k : Polynomial ℤ) * (1 - X) ^ k * (1 + X) ^ ((edges G).card - k) := by
    have hmap : ∀ σ ∈ (Finset.univ : Finset (Fin n → Bool)),
        ((edges G).filter (crosses σ)).card ∈ Finset.range ((edges G).card + 1) := by
      intro σ _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _))
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool => ((edges G).filter (crosses σ)).card = k),
            ∏ e ∈ edges G, ((1 : Polynomial ℤ) + C (edgeSpin σ e) * X))
        = ∑ _σ ∈ Finset.univ.filter (fun σ : Fin n → Bool => ((edges G).filter (crosses σ)).card = k),
            ((1 - X) ^ k * (1 + X) ^ ((edges G).card - k)) := by
            refine Finset.sum_congr rfl fun σ hσ => ?_
            rw [prod_one_add_edgeSpin_eq_cut, (Finset.mem_filter.mp hσ).2]
      _ = (cutCount G k : Polynomial ℤ) * (1 - X) ^ k * (1 + X) ^ ((edges G).card - k) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
            rfl
  have hR : (∑ σ : Fin n → Bool, ∏ e ∈ edges G, ((1 : Polynomial ℤ) + C (edgeSpin σ e) * X)) =
      C ((2 : ℤ) ^ n) * evenPoly G := by
    have hexp : ∀ σ : Fin n → Bool,
        (∏ e ∈ edges G, ((1 : Polynomial ℤ) + C (edgeSpin σ e) * X)) =
        ∑ F ∈ (edges G).powerset, C (∏ e ∈ F, edgeSpin σ e) * X ^ F.card := by
      intro σ
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun F _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, map_prod]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    calc (∑ F ∈ (edges G).powerset, ∑ σ : Fin n → Bool, C (∏ e ∈ F, edgeSpin σ e) * X ^ F.card)
        = ∑ F ∈ (edges G).powerset, C (∑ σ : Fin n → Bool, ∏ e ∈ F, edgeSpin σ e) * X ^ F.card := by
            refine Finset.sum_congr rfl fun F _ => ?_
            rw [← Finset.sum_mul, map_sum]
      _ = ∑ F ∈ (edges G).powerset,
            (if ∀ v, Even (incidentCount F v) then C ((2 : ℤ) ^ n) * X ^ F.card else 0) := by
            refine Finset.sum_congr rfl fun F hF => ?_
            rw [sum_prod_edgeSpin (Finset.mem_powerset.mp hF)]
            split_ifs <;> simp
      _ = ∑ F ∈ (edges G).powerset.filter (fun F => ∀ v, Even (incidentCount F v)),
            C ((2 : ℤ) ^ n) * X ^ F.card := by
            rw [Finset.sum_filter]
      _ = C ((2 : ℤ) ^ n) * evenPoly G := by
            rw [← Finset.mul_sum]
            rfl
  exact hL.symm.trans hR

private lemma evenPoly_eq_of_cutCount_eq {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hG : ∀ v, incidentCount (edges G) v = 3)
    (hH : ∀ v, incidentCount (edges H) v = 3)
    (hcut : ∀ k, cutCount G k = cutCount H k) :
    evenPoly G = evenPoly H := by
  have hm : (edges G).card = (edges H).card := card_edges_eq_of_cubic hG hH
  have heq : C ((2 : ℤ) ^ n) * evenPoly G = C ((2 : ℤ) ^ n) * evenPoly H := by
    rw [← van_der_waerden G, ← van_der_waerden H, hm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcut k]
  have h2ne : (C ((2 : ℤ) ^ n) : Polynomial ℤ) ≠ 0 := by simp
  exact mul_left_cancel₀ h2ne heq

end VanDerWaerden

section HolographicMod4

private abbrev R4 := Polynomial (ZMod 4)

private noncomputable def Tmat (x y : Bool) : R4 :=
  match x, y with
  | false, false => 1
  | false, true  => 1
  | true,  false => X
  | true,  true  => -1

private noncomputable def A_M {α : Type*} [Fintype α] (x : α → Bool) : R4 :=
  if (Finset.univ.filter fun a => x a = true).card ≤ 1 then 1 else 0

private noncomputable def B_M {α : Type*} [Fintype α] (y : α → Bool) : R4 :=
  if ∀ a, y a = false then 1 else if ∀ a, y a = true then X else 0

private noncomputable def A_prime (d : ℕ) : R4 :=
  match d with
  | 0 => 1 - X
  | 1 => 2 * X
  | 2 => -(1 - X)
  | _ => 2

private lemma local_edge_sum {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 2) (x : α → Bool) :
    (∑ y : α → Bool, (∏ a : α, Tmat (x a) (y a)) * B_M y) =
      (1 + X) * B_M x := by
  have e : α ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  let x' : Fin 2 → Bool := x ∘ e.symm
  have hB : ∀ y : α → Bool, B_M y = B_M (y ∘ e.symm) := by
    intro y
    unfold B_M
    have h0 : (∀ a : α, y a = false) ↔ (∀ i : Fin 2, (y ∘ e.symm) i = false) :=
      e.symm.forall_congr_right.symm
    have h1 : (∀ a : α, y a = true) ↔ (∀ i : Fin 2, (y ∘ e.symm) i = true) :=
      e.symm.forall_congr_right.symm
    by_cases hf : ∀ a : α, y a = false
    · rw [if_pos hf, if_pos (h0.mp hf)]
    · rw [if_neg hf, if_neg (h0.not.mp hf)]
      by_cases ht : ∀ a : α, y a = true
      · rw [if_pos ht, if_pos (h1.mp ht)]
      · rw [if_neg ht, if_neg (h1.not.mp ht)]
  have hBx : B_M x = B_M x' := hB x
  rw [hBx]
  have hsum : (∑ y : α → Bool, (∏ a : α, Tmat (x a) (y a)) * B_M y) =
      ∑ y' : Fin 2 → Bool, (∏ i : Fin 2, Tmat (x' i) (y' i)) * B_M y' := by
    refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ fun y => ?_
    rw [hB y]
    congr 1
    exact Fintype.prod_equiv e _ _ fun a => by simp [x']
  rw [hsum]
  have hfin : (∑ y' : Fin 2 → Bool, (∏ i : Fin 2, Tmat (x' i) (y' i)) * B_M y') =
      ∑ b0 : Bool, ∑ b1 : Bool,
        Tmat (x' 0) b0 * Tmat (x' 1) b1 * B_M ![b0, b1] := by
    let eqv : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun f => (f 0, f 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun f => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.sum_equiv eqv _ (fun p => Tmat (x' 0) p.1 * Tmat (x' 1) p.2 * B_M ![p.1, p.2])]
    · rw [Fintype.sum_prod_type]
    · intro f
      have hf : ![f 0, f 1] = f := by ext i; fin_cases i <;> rfl
      simp [eqv, Fin.prod_univ_two, hf]
  rw [hfin]
  have hBx' : B_M x' = B_M ![x' 0, x' 1] := by
    congr 1; ext i; fin_cases i <;> rfl
  rw [hBx']
  cases hx0 : x' 0 <;> cases hx1 : x' 1 <;>
    simp [Tmat, B_M, Fin.forall_fin_two] <;> ring

private lemma card_fin3_vec (b0 b1 b2 : Bool) :
    (Finset.univ.filter fun i : Fin 3 => ![b0, b1, b2] i = true).card =
      b0.toNat + b1.toNat + b2.toNat := by
  revert b0 b1 b2
  decide

private lemma local_vertex_sum {β : Type*} [Fintype β] [DecidableEq β]
    (hcard : Fintype.card β = 3) (y : β → Bool) :
    (∑ x : β → Bool, A_M x * ∏ b : β, Tmat (x b) (y b)) =
      A_prime (Finset.univ.filter fun b => y b = true).card := by
  have e : β ≃ Fin 3 := Fintype.equivFinOfCardEq hcard
  let y' : Fin 3 → Bool := y ∘ e.symm
  have hA : ∀ x : β → Bool, A_M x = A_M (x ∘ e.symm) := by
    intro x
    unfold A_M
    have hc : (Finset.univ.filter fun b : β => x b = true).card =
        (Finset.univ.filter fun i : Fin 3 => x (e.symm i) = true).card := by
      refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        simpa using hb
      · intro b1 _ b2 _ h; exact e.injective h
      · intro i hi
        refine ⟨e.symm i, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
    simp only [Function.comp_apply, hc]
  have hcard_y : (Finset.univ.filter fun b : β => y b = true).card =
      (Finset.univ.filter fun i : Fin 3 => y' i = true).card := by
    refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      simpa [y'] using hb
    · intro b1 _ b2 _ h; exact e.injective h
    · intro i hi
      refine ⟨e.symm i, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
  rw [hcard_y]
  have hsum : (∑ x : β → Bool, A_M x * ∏ b : β, Tmat (x b) (y b)) =
      ∑ x' : Fin 3 → Bool, A_M x' * ∏ i : Fin 3, Tmat (x' i) (y' i) := by
    refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ fun x => ?_
    rw [hA x]
    congr 1
    exact Fintype.prod_equiv e _ _ fun b => by simp [y']
  rw [hsum]
  have hfin : (∑ x' : Fin 3 → Bool, A_M x' * ∏ i : Fin 3, Tmat (x' i) (y' i)) =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        A_M ![b0, b1, b2] * (Tmat b0 (y' 0) * Tmat b1 (y' 1) * Tmat b2 (y' 2)) := by
    let eqv : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
      { toFun := fun f => (f 0, f 1, f 2)
        invFun := fun p => ![p.1, p.2.1, p.2.2]
        left_inv := fun f => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [Fintype.sum_equiv eqv _ (fun p => A_M ![p.1, p.2.1, p.2.2] *
        (Tmat p.1 (y' 0) * Tmat p.2.1 (y' 1) * Tmat p.2.2 (y' 2)))]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b0 _ => ?_
      rw [Fintype.sum_prod_type]
    · intro f
      have hf : ![f 0, f 1, f 2] = f := by ext i; fin_cases i <;> rfl
      simp [eqv, Fin.prod_univ_three, hf, mul_assoc]
  rw [hfin]
  have hy' : y' = ![y' 0, y' 1, y' 2] := by ext i; fin_cases i <;> rfl
  have hdy : (Finset.univ.filter fun i : Fin 3 => y' i = true).card =
      (y' 0).toNat + (y' 1).toNat + (y' 2).toNat := by
    conv_lhs => rw [hy']
    exact card_fin3_vec (y' 0) (y' 1) (y' 2)
  rw [hdy]
  have h3eq : (3 : R4) = -1 := by
    rw [← map_ofNat C 3, show (3 : ZMod 4) = -1 by decide, map_neg, map_one]
  have h2eq : (-2 : R4) = 2 := by
    rw [← map_ofNat C 2, ← map_neg, show -(2 : ZMod 4) = 2 by decide]
  cases hy0 : y' 0 <;> cases hy1 : y' 1 <;> cases hy2 : y' 2 <;>
    simp [Tmat, A_M, A_prime, card_fin3_vec] <;>
    ring_nf <;>
    simp [h3eq, h2eq]
  all_goals ring

private abbrev Flags {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {p : Fin n × Sym2 (Fin n) // p.2 ∈ edges G ∧ p.1 ∈ p.2}

private noncomputable instance {n : ℕ} (G : SimpleGraph (Fin n)) : Fintype (Flags G) := by
  classical
  infer_instance

private def edgeEquiv {n : ℕ} (G : SimpleGraph (Fin n)) :
    Flags G ≃ Σ e : {e // e ∈ edges G}, {v : Fin n // v ∈ e.1} where
  toFun p := ⟨⟨p.1.2, p.2.1⟩, ⟨p.1.1, p.2.2⟩⟩
  invFun q := ⟨(q.2.1, q.1.1), ⟨q.1.2, q.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def vertEquiv {n : ℕ} (G : SimpleGraph (Fin n)) :
    Flags G ≃ Σ v : Fin n, {e : Sym2 (Fin n) // e ∈ edges G ∧ v ∈ e} where
  toFun p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  invFun q := ⟨(q.1, q.2.1), q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def matchingPoly4 {n : ℕ} (G : SimpleGraph (Fin n)) : R4 := by
  classical
  exact ∑ F ∈ (edges G).powerset.filter (fun F => ∀ v, incidentCount F v ≤ 1),
    (X : R4) ^ F.card

private lemma matchingPoly4_coeff {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    (matchingPoly4 G).coeff k = (matchingCount G k : ZMod 4) := by
  classical
  unfold matchingPoly4 matchingCount
  rw [finsetSum_coeff]
  simp_rw [coeff_X_pow]
  rw [Finset.sum_boole]
  congr 2
  ext F
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3.symm, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨⟨h1, h2⟩, h3.symm⟩⟩

private lemma card_vert_fiber {n : ℕ} {G : SimpleGraph (Fin n)} (v : Fin n) :
    Fintype.card {e : Sym2 (Fin n) // e ∈ edges G ∧ v ∈ e} = incidentCount (edges G) v := by
  classical
  unfold incidentCount
  rw [Fintype.card]
  exact Finset.card_bij (fun e _ => e.1)
    (fun e _ => Finset.mem_filter.mpr e.2)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun e he => ⟨⟨e, Finset.mem_filter.mp he⟩, Finset.mem_univ _, rfl⟩)

private lemma card_edge_fiber {n : ℕ} {G : SimpleGraph (Fin n)} (e : {e // e ∈ edges G}) :
    Fintype.card {v : Fin n // v ∈ e.1} = 2 := by
  classical
  rw [Fintype.card_subtype]
  exact card_filter_mem_edge (edge_not_isDiag e.2)

private lemma prod_B_M_eq_zero_or_subset {n : ℕ} (G : SimpleGraph (Fin n))
    (x : Flags G → Bool) :
    (∏ e : {e // e ∈ edges G}, B_M (fun v : {v : Fin n // v ∈ e.1} => x ⟨(v.1, e.1), ⟨e.2, v.2⟩⟩)) =
      if ∀ (p q : Flags G), p.1.2 = q.1.2 → x p = x q then
        (X : R4) ^ ((edges G).filter (fun e => ∃ h : Flags G, h.1.2 = e ∧ x h = true)).card
      else 0 := by
  classical
  by_cases hconst : ∀ (p q : Flags G), p.1.2 = q.1.2 → x p = x q
  · rw [if_pos hconst]
    have hfactor : ∀ e : {e // e ∈ edges G},
        B_M (fun v : {v : Fin n // v ∈ e.1} => x ⟨(v.1, e.1), ⟨e.2, v.2⟩⟩) =
        if (∃ h : Flags G, h.1.2 = e.1 ∧ x h = true) then X else 1 := by
      intro e
      have hcard := card_edge_fiber e
      have hne : Nonempty {v : Fin n // v ∈ e.1} := Fintype.card_pos_iff.mp (by omega)
      rcases hne with ⟨v0⟩
      let p0 : Flags G := ⟨(v0.1, e.1), ⟨e.2, v0.2⟩⟩
      have hall_eq : ∀ v : {v : Fin n // v ∈ e.1},
          x ⟨(v.1, e.1), ⟨e.2, v.2⟩⟩ = x p0 := fun v => hconst _ p0 rfl
      cases hx0 : x p0
      · have hno : ¬ ∃ h : Flags G, h.1.2 = e.1 ∧ x h = true := by
          rintro ⟨h, he, hxt⟩
          have := hconst h p0 he
          rw [hxt, hx0] at this
          exact Bool.noConfusion this
        have hfalse : ∀ v : {v : Fin n // v ∈ e.1}, x ⟨(v.1, e.1), ⟨e.2, v.2⟩⟩ = false := by
          intro v; rw [hall_eq v, hx0]
        simp [B_M, hfalse, hno]
      · have hyes : ∃ h : Flags G, h.1.2 = e.1 ∧ x h = true := ⟨p0, rfl, hx0⟩
        have htrue : ∀ v : {v : Fin n // v ∈ e.1}, x ⟨(v.1, e.1), ⟨e.2, v.2⟩⟩ = true := by
          intro v; rw [hall_eq v, hx0]
        have hnfalse : ¬ ∀ v : {v : Fin n // v ∈ e.1}, x ⟨(v.1, e.1), ⟨e.2, v.2⟩⟩ = false := by
          intro hf
          have := hf v0
          rw [htrue v0] at this
          exact Bool.noConfusion this
        unfold B_M
        rw [if_neg hnfalse, if_pos htrue, if_pos hyes]
    simp_rw [hfactor]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact Finset.mem_filter.mpr ⟨e.2, he⟩
    · intro e1 _ e2 _ h; exact Subtype.ext h
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, hex⟩
      exact ⟨⟨e, heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩, rfl⟩
  · rw [if_neg hconst]
    push Not at hconst
    rcases hconst with ⟨p, q, heq, hne⟩
    let e0 : {e // e ∈ edges G} := ⟨p.1.2, p.2.1⟩
    refine Finset.prod_eq_zero (Finset.mem_univ e0) ?_
    unfold B_M
    have hqmem : q.1.1 ∈ e0.1 := by
      show q.1.1 ∈ p.1.2
      rw [heq]
      exact q.2.2
    have hnf : ¬ ∀ v : {v : Fin n // v ∈ e0.1}, x ⟨(v.1, e0.1), ⟨e0.2, v.2⟩⟩ = false := by
      intro hf
      have hp := hf ⟨p.1.1, p.2.2⟩
      have hq := hf ⟨q.1.1, hqmem⟩
      have hp' : (⟨(p.1.1, e0.1), ⟨e0.2, p.2.2⟩⟩ : Flags G) = p := by
        apply Subtype.ext; exact Prod.ext rfl rfl
      have hq' : (⟨(q.1.1, e0.1), ⟨e0.2, hqmem⟩⟩ : Flags G) = q := by
        apply Subtype.ext; exact Prod.ext rfl heq
      rw [hp'] at hp; rw [hq'] at hq
      exact hne (hp.trans hq.symm)
    have hnt : ¬ ∀ v : {v : Fin n // v ∈ e0.1}, x ⟨(v.1, e0.1), ⟨e0.2, v.2⟩⟩ = true := by
      intro ht
      have hp := ht ⟨p.1.1, p.2.2⟩
      have hq := ht ⟨q.1.1, hqmem⟩
      have hp' : (⟨(p.1.1, e0.1), ⟨e0.2, p.2.2⟩⟩ : Flags G) = p := by
        apply Subtype.ext; exact Prod.ext rfl rfl
      have hq' : (⟨(q.1.1, e0.1), ⟨e0.2, hqmem⟩⟩ : Flags G) = q := by
        apply Subtype.ext; exact Prod.ext rfl heq
      rw [hp'] at hp; rw [hq'] at hq
      exact hne (hp.trans hq.symm)
    simp only [hnf, hnt, ↓reduceIte]

private lemma sum_const_flags_eq_powerset {n : ℕ} (G : SimpleGraph (Fin n))
    (f : (Flags G → Bool) → R4) :
    (∑ x : Flags G → Bool,
      if ∀ (p q : Flags G), p.1.2 = q.1.2 → x p = x q then f x else 0) =
    ∑ F ∈ (edges G).powerset, f (fun h => decide (h.1.2 ∈ F)) := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ => (edges G).filter (fun e => ∃ h : Flags G, h.1.2 = e ∧ x h = true))
    ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · intro x1 hx1 x2 hx2 hEq
    have hc1 := (Finset.mem_filter.mp hx1).2
    have hc2 := (Finset.mem_filter.mp hx2).2
    funext p
    have hiff : x1 p = true ↔ x2 p = true := by
      have hmem : p.1.2 ∈ (edges G).filter (fun e => ∃ h : Flags G, h.1.2 = e ∧ x1 h = true) ↔
          p.1.2 ∈ (edges G).filter (fun e => ∃ h : Flags G, h.1.2 = e ∧ x2 h = true) := by
        rw [hEq]
      simp only [Finset.mem_filter, p.2.1, true_and] at hmem
      constructor
      · intro h1
        rcases hmem.mp ⟨p, rfl, h1⟩ with ⟨q, hqp, h2⟩
        rw [hc2 p q hqp.symm]; exact h2
      · intro h2
        rcases hmem.mpr ⟨p, rfl, h2⟩ with ⟨q, hqp, h1⟩
        rw [hc1 p q hqp.symm]; exact h1
    cases h1 : x1 p <;> cases h2 : x2 p <;> simp_all
  · intro F hF
    let xF : Flags G → Bool := fun h => decide (h.1.2 ∈ F)
    refine ⟨xF, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro p q hpq
      simp [xF, hpq]
    · ext e
      simp only [Finset.mem_filter, xF, decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨h, rfl, hmem⟩⟩; exact hmem
      · intro heF
        have heG : e ∈ edges G := Finset.mem_powerset.mp hF heF
        have hne : Nonempty {v : Fin n // v ∈ e} :=
          Fintype.card_pos_iff.mp (by rw [card_edge_fiber ⟨e, heG⟩]; omega)
        rcases hne with ⟨v0⟩
        exact ⟨heG, ⟨⟨(v0.1, e), ⟨heG, v0.2⟩⟩, rfl, heF⟩⟩
  · intro x hx
    have hc := (Finset.mem_filter.mp hx).2
    congr 1
    funext p
    simp only [Finset.mem_filter, p.2.1, true_and]
    cases hxp : x p
    · symm
      rw [decide_eq_false_iff_not]
      rintro ⟨q, hqp, hxq⟩
      rw [hc q p hqp, hxp] at hxq
      exact Bool.noConfusion hxq
    · symm
      rw [decide_eq_true_eq]
      exact ⟨p, rfl, hxp⟩

private lemma prod_A_prime_non_even {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : ∀ v, incidentCount (edges G) v = 3)
    {F : Finset (Sym2 (Fin n))} (hF : F ⊆ edges G)
    (hnot : ¬ ∀ v, Even (incidentCount F v)) :
    (∏ v : Fin n, A_prime (incidentCount F v)) = 0 := by
  push Not at hnot
  rcases hnot with ⟨v1, hv1⟩
  have hodd1 : Odd (incidentCount F v1) := Nat.not_even_iff_odd.mp hv1
  have hv2_ex : ∃ v2 : Fin n, v2 ≠ v1 ∧ Odd (incidentCount F v2) := by
    by_contra hno
    push Not at hno
    have hev_rest : Even (∑ v ∈ Finset.univ.erase v1, incidentCount F v) := by
      refine Finset.even_sum _ fun v hv => ?_
      have hne : v ≠ v1 := (Finset.mem_erase.mp hv).1
      exact Nat.not_odd_iff_even.mp (hno v hne)
    have hsum : ∑ v : Fin n, incidentCount F v =
        incidentCount F v1 + ∑ v ∈ Finset.univ.erase v1, incidentCount F v :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ v1)).symm
    have hsum_even : Even (∑ v : Fin n, incidentCount F v) := by
      rw [sum_incidentCount hF]
      exact ⟨F.card, by ring⟩
    rw [hsum] at hsum_even
    have hodd_sum : Odd (incidentCount F v1 + ∑ v ∈ Finset.univ.erase v1, incidentCount F v) :=
      hodd1.add_even hev_rest
    exact (Nat.not_even_iff_odd.mpr hodd_sum) hsum_even
  rcases hv2_ex with ⟨v2, hne, hodd2⟩
  have hdiv2 : ∀ v : Fin n, Odd (incidentCount F v) → (2 : R4) ∣ A_prime (incidentCount F v) := by
    intro v hodd
    have hle : incidentCount F v ≤ 3 := by
      rw [← hG v]
      exact Finset.card_le_card (Finset.filter_subset_filter _ hF)
    have h13 : incidentCount F v = 1 ∨ incidentCount F v = 3 := by
      rcases hodd with ⟨k, hk⟩
      omega
    rcases h13 with h1 | h3
    · rw [h1]; exact ⟨X, rfl⟩
    · rw [h3]; exact ⟨1, by simp [A_prime]⟩
  rcases hdiv2 v1 hodd1 with ⟨c1, hc1⟩
  rcases hdiv2 v2 hodd2 with ⟨c2, hc2⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v1)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase v1) _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v2⟩)]
  rw [hc1, hc2]
  have h4 : (2 : R4) * (2 : R4) = 0 := by
    rw [← map_ofNat C 2, ← map_mul, show (2 : ZMod 4) * 2 = 0 by decide, map_zero]
  calc (2 * c1) * ((2 * c2) * ∏ x ∈ (Finset.univ.erase v1).erase v2, A_prime (incidentCount F x))
      = ((2 : R4) * (2 : R4)) *
        (c1 * c2 * ∏ x ∈ (Finset.univ.erase v1).erase v2, A_prime (incidentCount F x)) := by ring
    _ = 0 := by rw [h4, zero_mul]

private lemma prod_A_prime_even {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : ∀ v, incidentCount (edges G) v = 3)
    {F : Finset (Sym2 (Fin n))} (hF : F ⊆ edges G)
    (hev : ∀ v, Even (incidentCount F v)) :
    (∏ v : Fin n, A_prime (incidentCount F v)) = (1 - X) ^ n * (-1 : R4) ^ F.card := by
  have hterm : ∀ v : Fin n,
      A_prime (incidentCount F v) = (1 - X) * (-1 : R4) ^ (incidentCount F v / 2) := by
    intro v
    have hle : incidentCount F v ≤ 3 := by
      rw [← hG v]
      exact Finset.card_le_card (Finset.filter_subset_filter _ hF)
    rcases hev v with ⟨k, hk⟩
    have h02 : incidentCount F v = 0 ∨ incidentCount F v = 2 := by omega
    rcases h02 with h0 | h2
    · simp [h0, A_prime]
    · simp [h2, A_prime]
  calc (∏ v : Fin n, A_prime (incidentCount F v))
      = ∏ v : Fin n, ((1 - X) * (-1 : R4) ^ (incidentCount F v / 2)) :=
          Finset.prod_congr rfl fun v _ => hterm v
    _ = (∏ _v : Fin n, (1 - X : R4)) * (∏ v : Fin n, (-1 : R4) ^ (incidentCount F v / 2)) :=
          Finset.prod_mul_distrib
    _ = (1 - X) ^ n * (-1 : R4) ^ (∑ v : Fin n, incidentCount F v / 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
    _ = (1 - X) ^ n * (-1 : R4) ^ F.card := by
          congr 2
          have h2sum : 2 * ∑ v : Fin n, incidentCount F v / 2 = 2 * F.card := by
            rw [Finset.mul_sum, ← sum_incidentCount hF]
            refine Finset.sum_congr rfl fun v _ => ?_
            rcases hev v with ⟨k, hk⟩
            omega
          omega

private lemma holographic_mod4 {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : ∀ v, incidentCount (edges G) v = 3) :
    (1 + X) ^ (edges G).card * matchingPoly4 G =
      (1 - X) ^ n * ((evenPoly G).map (Int.castRingHom (ZMod 4))).comp (-X) := by
  classical
  let S : R4 := ∑ x : Flags G → Bool, ∑ y : Flags G → Bool,
    (∏ v : Fin n, A_M (fun e : {e : Sym2 (Fin n) // e ∈ edges G ∧ v ∈ e} =>
        x ⟨(v, e.1), e.2⟩)) *
    (∏ h : Flags G, Tmat (x h) (y h)) *
    (∏ e : {e // e ∈ edges G}, B_M (fun v : {v : Fin n // v ∈ e.1} =>
        y ⟨(v.1, e.1), ⟨e.2, v.2⟩⟩))

  have hS1 : S = (1 + X) ^ (edges G).card * matchingPoly4 G := by
    have hinner : ∀ x : Flags G → Bool,
        (∑ y : Flags G → Bool,
          (∏ h : Flags G, Tmat (x h) (y h)) *
          (∏ e : {e // e ∈ edges G}, B_M (fun v : {v : Fin n // v ∈ e.1} =>
            y ⟨(v.1, e.1), ⟨e.2, v.2⟩⟩))) =
        (1 + X) ^ (edges G).card *
          (∏ e : {e // e ∈ edges G}, B_M (fun v : {v : Fin n // v ∈ e.1} =>
            x ⟨(v.1, e.1), ⟨e.2, v.2⟩⟩)) := by
      intro x
      let eqvY : (Flags G → Bool) ≃
          ∀ e : {e // e ∈ edges G}, ({v : Fin n // v ∈ e.1} → Bool) :=
        { toFun := fun y e v => y ⟨(v.1, e.1), ⟨e.2, v.2⟩⟩
          invFun := fun y' h => y' ⟨h.1.2, h.2.1⟩ ⟨h.1.1, h.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hrew : (∑ y : Flags G → Bool,
          (∏ h : Flags G, Tmat (x h) (y h)) *
          (∏ e : {e // e ∈ edges G}, B_M (fun v : {v : Fin n // v ∈ e.1} =>
            y ⟨(v.1, e.1), ⟨e.2, v.2⟩⟩))) =
          ∑ y' : ∀ e : {e // e ∈ edges G}, ({v : Fin n // v ∈ e.1} → Bool),
            ∏ e : {e // e ∈ edges G},
              (∏ v : {v : Fin n // v ∈ e.1}, Tmat (x ⟨(v.1, e.1), ⟨e.2, v.2⟩⟩) (y' e v)) *
              B_M (y' e) := by
        refine Fintype.sum_equiv eqvY _ _ fun y => ?_
        rw [Finset.prod_mul_distrib]
        congr 1
        rw [← Fintype.prod_sigma']
        exact Fintype.prod_equiv (edgeEquiv G) _ _ fun _ => rfl
      rw [hrew]
      rw [← Fintype.prod_sum (fun (e : {e // e ∈ edges G}) (ye : {v : Fin n // v ∈ e.1} → Bool) =>
        (∏ v : {v : Fin n // v ∈ e.1}, Tmat (x ⟨(v.1, e.1), ⟨e.2, v.2⟩⟩) (ye v)) * B_M ye)]
      calc (∏ e : {e // e ∈ edges G},
            ∑ ye : {v : Fin n // v ∈ e.1} → Bool,
              (∏ v : {v : Fin n // v ∈ e.1}, Tmat (x ⟨(v.1, e.1), ⟨e.2, v.2⟩⟩) (ye v)) * B_M ye)
          = ∏ e : {e // e ∈ edges G},
              ((1 + X) * B_M (fun v : {v : Fin n // v ∈ e.1} => x ⟨(v.1, e.1), ⟨e.2, v.2⟩⟩)) := by
              refine Finset.prod_congr rfl fun e _ => ?_
              exact local_edge_sum (card_edge_fiber e) _
        _ = (1 + X) ^ (edges G).card *
              ∏ e : {e // e ∈ edges G}, B_M (fun v : {v : Fin n // v ∈ e.1} =>
                x ⟨(v.1, e.1), ⟨e.2, v.2⟩⟩) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    calc S = ∑ x : Flags G → Bool,
              (∏ v : Fin n, A_M (fun e : {e : Sym2 (Fin n) // e ∈ edges G ∧ v ∈ e} =>
                x ⟨(v, e.1), e.2⟩)) *
              (∑ y : Flags G → Bool,
                (∏ h : Flags G, Tmat (x h) (y h)) *
                (∏ e : {e // e ∈ edges G}, B_M (fun v : {v : Fin n // v ∈ e.1} =>
                  y ⟨(v.1, e.1), ⟨e.2, v.2⟩⟩))) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
      _ = (1 + X) ^ (edges G).card *
            ∑ x : Flags G → Bool,
              (∏ v : Fin n, A_M (fun e : {e : Sym2 (Fin n) // e ∈ edges G ∧ v ∈ e} =>
                x ⟨(v, e.1), e.2⟩)) *
              (∏ e : {e // e ∈ edges G}, B_M (fun v : {v : Fin n // v ∈ e.1} =>
                x ⟨(v.1, e.1), ⟨e.2, v.2⟩⟩)) := by
            simp_rw [hinner]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
      _ = (1 + X) ^ (edges G).card * matchingPoly4 G := by
            congr 1
            have hstep : (∑ x : Flags G → Bool,
                (∏ v : Fin n, A_M (fun e : {e : Sym2 (Fin n) // e ∈ edges G ∧ v ∈ e} =>
                  x ⟨(v, e.1), e.2⟩)) *
                (∏ e : {e // e ∈ edges G}, B_M (fun v : {v : Fin n // v ∈ e.1} =>
                  x ⟨(v.1, e.1), ⟨e.2, v.2⟩⟩))) =
              ∑ x : Flags G → Bool,
                if ∀ (p q : Flags G), p.1.2 = q.1.2 → x p = x q then
                  (∏ v : Fin n, A_M (fun e : {e : Sym2 (Fin n) // e ∈ edges G ∧ v ∈ e} =>
                    x ⟨(v, e.1), e.2⟩)) *
                  (X : R4) ^ ((edges G).filter (fun e => ∃ h : Flags G, h.1.2 = e ∧ x h = true)).card
                else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [prod_B_M_eq_zero_or_subset]
              split_ifs <;> simp
            rw [hstep, sum_const_flags_eq_powerset]
            unfold matchingPoly4
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun F hF => ?_
            have hcardF : ((edges G).filter (fun e => ∃ h : Flags G, h.1.2 = e ∧ decide (h.1.2 ∈ F) = true)).card =
                F.card := by
              congr 1
              ext e
              simp only [Finset.mem_filter, decide_eq_true_eq]
              constructor
              · rintro ⟨_, ⟨h, rfl, hmem⟩⟩; exact hmem
              · intro heF
                have heG : e ∈ edges G := Finset.mem_powerset.mp hF heF
                have hne : Nonempty {v : Fin n // v ∈ e} :=
                  Fintype.card_pos_iff.mp (by rw [card_edge_fiber ⟨e, heG⟩]; omega)
                rcases hne with ⟨v0⟩
                exact ⟨heG, ⟨⟨(v0.1, e), ⟨heG, v0.2⟩⟩, rfl, heF⟩⟩
            have hAprod : (∏ v : Fin n, A_M (fun e : {e : Sym2 (Fin n) // e ∈ edges G ∧ v ∈ e} =>
                decide (e.1 ∈ F))) =
                if ∀ v, incidentCount F v ≤ 1 then (1 : R4) else 0 := by
              have hAv : ∀ v : Fin n,
                  A_M (fun e : {e : Sym2 (Fin n) // e ∈ edges G ∧ v ∈ e} => decide (e.1 ∈ F)) =
                  if incidentCount F v ≤ 1 then 1 else 0 := by
                intro v
                unfold A_M
                have hcv : (Finset.univ.filter fun e : {e : Sym2 (Fin n) // e ∈ edges G ∧ v ∈ e} =>
                    decide (e.1 ∈ F) = true).card = incidentCount F v := by
                  unfold incidentCount
                  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
                  · intro e he
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at he
                    exact Finset.mem_filter.mpr ⟨he, e.2.2⟩
                  · intro e1 _ e2 _ h; exact Subtype.ext h
                  · intro e he
                    rcases Finset.mem_filter.mp he with ⟨heF, hve⟩
                    exact ⟨⟨e, ⟨Finset.mem_powerset.mp hF heF, hve⟩⟩, by simp [heF], rfl⟩
                rw [hcv]
              simp_rw [hAv]
              by_cases hall : ∀ v, incidentCount F v ≤ 1
              · simp [hall]
              · simp only [hall, ↓reduceIte]
                push Not at hall
                rcases hall with ⟨v, hv⟩
                exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [Nat.not_le.mpr hv])
            rw [hcardF, hAprod]
            split_ifs <;> simp

  have hS2 : S = (1 - X) ^ n * ((evenPoly G).map (Int.castRingHom (ZMod 4))).comp (-X) := by
    have hinner : ∀ y : Flags G → Bool,
        (∑ x : Flags G → Bool,
          (∏ v : Fin n, A_M (fun e : {e : Sym2 (Fin n) // e ∈ edges G ∧ v ∈ e} =>
            x ⟨(v, e.1), e.2⟩)) *
          (∏ h : Flags G, Tmat (x h) (y h))) =
        ∏ v : Fin n, A_prime (Finset.univ.filter
          fun e : {e : Sym2 (Fin n) // e ∈ edges G ∧ v ∈ e} => y ⟨(v, e.1), e.2⟩ = true).card := by
      intro y
      let eqvX : (Flags G → Bool) ≃
          ∀ v : Fin n, ({e : Sym2 (Fin n) // e ∈ edges G ∧ v ∈ e} → Bool) :=
        { toFun := fun x v e => x ⟨(v, e.1), e.2⟩
          invFun := fun x' h => x' h.1.1 ⟨h.1.2, h.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hrew : (∑ x : Flags G → Bool,
          (∏ v : Fin n, A_M (fun e : {e : Sym2 (Fin n) // e ∈ edges G ∧ v ∈ e} =>
            x ⟨(v, e.1), e.2⟩)) *
          (∏ h : Flags G, Tmat (x h) (y h))) =
          ∑ x' : ∀ v : Fin n, ({e : Sym2 (Fin n) // e ∈ edges G ∧ v ∈ e} → Bool),
            ∏ v : Fin n,
              A_M (x' v) *
              ∏ e : {e : Sym2 (Fin n) // e ∈ edges G ∧ v ∈ e}, Tmat (x' v e) (y ⟨(v, e.1), e.2⟩) := by
        refine Fintype.sum_equiv eqvX _ _ fun x => ?_
        rw [Finset.prod_mul_distrib]
        congr 1
        rw [← Fintype.prod_sigma']
        exact Fintype.prod_equiv (vertEquiv G) _ _ fun _ => rfl
      rw [hrew]
      rw [← Fintype.prod_sum (fun (v : Fin n) (xv : {e : Sym2 (Fin n) // e ∈ edges G ∧ v ∈ e} → Bool) =>
        A_M xv * ∏ e : {e : Sym2 (Fin n) // e ∈ edges G ∧ v ∈ e}, Tmat (xv e) (y ⟨(v, e.1), e.2⟩))]
      refine Finset.prod_congr rfl fun v _ => ?_
      have hcv : Fintype.card {e : Sym2 (Fin n) // e ∈ edges G ∧ v ∈ e} = 3 := by
        rw [card_vert_fiber, hG v]
      exact local_vertex_sum hcv _
    calc S = ∑ y : Flags G → Bool,
              (∑ x : Flags G → Bool,
                (∏ v : Fin n, A_M (fun e : {e : Sym2 (Fin n) // e ∈ edges G ∧ v ∈ e} =>
                  x ⟨(v, e.1), e.2⟩)) *
                (∏ h : Flags G, Tmat (x h) (y h))) *
              (∏ e : {e // e ∈ edges G}, B_M (fun v : {v : Fin n // v ∈ e.1} =>
                y ⟨(v.1, e.1), ⟨e.2, v.2⟩⟩)) := by
            dsimp only [S]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_mul]
      _ = ∑ y : Flags G → Bool,
            if ∀ (p q : Flags G), p.1.2 = q.1.2 → y p = y q then
              (∏ v : Fin n, A_prime (Finset.univ.filter
                fun e : {e : Sym2 (Fin n) // e ∈ edges G ∧ v ∈ e} => y ⟨(v, e.1), e.2⟩ = true).card) *
              (X : R4) ^ ((edges G).filter (fun e => ∃ h : Flags G, h.1.2 = e ∧ y h = true)).card
            else 0 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [hinner y, prod_B_M_eq_zero_or_subset]
            split_ifs <;> simp
      _ = ∑ F ∈ (edges G).powerset,
            (∏ v : Fin n, A_prime (incidentCount F v)) * (X : R4) ^ F.card := by
            rw [sum_const_flags_eq_powerset]
            refine Finset.sum_congr rfl fun F hF => ?_
            have hcardF : ((edges G).filter (fun e => ∃ h : Flags G, h.1.2 = e ∧ decide (h.1.2 ∈ F) = true)).card =
                F.card := by
              congr 1
              ext e
              simp only [Finset.mem_filter, decide_eq_true_eq]
              constructor
              · rintro ⟨_, ⟨h, rfl, hmem⟩⟩; exact hmem
              · intro heF
                have heG : e ∈ edges G := Finset.mem_powerset.mp hF heF
                have hne : Nonempty {v : Fin n // v ∈ e} :=
                  Fintype.card_pos_iff.mp (by rw [card_edge_fiber ⟨e, heG⟩]; omega)
                rcases hne with ⟨v0⟩
                exact ⟨heG, ⟨⟨(v0.1, e), ⟨heG, v0.2⟩⟩, rfl, heF⟩⟩
            have hdeg : ∀ v : Fin n,
                (Finset.univ.filter fun e : {e : Sym2 (Fin n) // e ∈ edges G ∧ v ∈ e} =>
                  decide (e.1 ∈ F) = true).card = incidentCount F v := by
              intro v
              unfold incidentCount
              refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
              · intro e he
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at he
                exact Finset.mem_filter.mpr ⟨he, e.2.2⟩
              · intro e1 _ e2 _ h; exact Subtype.ext h
              · intro e he
                rcases Finset.mem_filter.mp he with ⟨heF, hve⟩
                exact ⟨⟨e, ⟨Finset.mem_powerset.mp hF heF, hve⟩⟩, by simp [heF], rfl⟩
            simp_rw [hdeg, hcardF]
      _ = ∑ F ∈ (edges G).powerset.filter (fun F => ∀ v, Even (incidentCount F v)),
            (1 - X) ^ n * (-X : R4) ^ F.card := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun F hF => ?_
            have hFsub : F ⊆ edges G := Finset.mem_powerset.mp hF
            by_cases hev : ∀ v, Even (incidentCount F v)
            · rw [if_pos hev, prod_A_prime_even hG hFsub hev, mul_assoc, ← mul_pow]
              ring_nf
            · rw [if_neg hev, prod_A_prime_non_even hG hFsub hev, zero_mul]
      _ = (1 - X) ^ n * ((evenPoly G).map (Int.castRingHom (ZMod 4))).comp (-X) := by
            rw [← Finset.mul_sum]
            congr 1
            unfold evenPoly
            rw [Polynomial.map_sum, Polynomial.sum_comp]
            refine Finset.sum_congr rfl fun F _ => ?_
            simp [Polynomial.map_pow, Polynomial.pow_comp]

  exact hS1.symm.trans hS2

private lemma cancel_one_add_X_pow {R : Type*} [CommRing R] (m : ℕ) (P Q : Polynomial R)
    (h : (1 + X) ^ m * P = (1 + X) ^ m * Q) : P = Q := by
  have hD : (1 + X) ^ m * (P - Q) = 0 := by rw [mul_sub, h, sub_self]
  have hcoeff0 : ((1 + X : Polynomial R) ^ m).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_one, eval_X, add_zero, one_pow]
  have hzero : ∀ k, (P - Q).coeff k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hk : ((1 + X) ^ m * (P - Q)).coeff k = 0 := by rw [hD]; rfl
      rw [coeff_mul] at hk
      have hmem : (0, k) ∈ Finset.HasAntidiagonal.antidiagonal k := by simp
      rw [← Finset.add_sum_erase _ _ hmem] at hk
      have hrest : ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (0, k),
          ((1 + X : Polynomial R) ^ m).coeff x.1 * (P - Q).coeff x.2 = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rcases Finset.mem_erase.mp hx with ⟨hne, hanti⟩
        have hsum : x.1 + x.2 = k := by simpa using hanti
        have hlt : x.2 < k := by
          by_contra hge
          have hx2 : x.2 = k := by omega
          have hx1 : x.1 = 0 := by omega
          exact hne (Prod.ext hx1 hx2)
        rw [ih x.2 hlt, mul_zero]
      rw [hrest, add_zero, hcoeff0, one_mul] at hk
      exact hk
  have hPQ : P - Q = 0 := by
    ext k
    simp [hzero k]
  exact sub_eq_zero.mp hPQ

end HolographicMod4

end OMA.P_mo_480878

theorem OMA.solution : type_of% @OMA.S_mo_480878.main := by
  intro n G H hG hH hcut k
  have heven : OMA.P_mo_480878.evenPoly G = OMA.P_mo_480878.evenPoly H :=
    OMA.P_mo_480878.evenPoly_eq_of_cutCount_eq hG hH hcut
  have hm : (OMA.S_mo_480878.edges G).card = (OMA.S_mo_480878.edges H).card :=
    OMA.P_mo_480878.card_edges_eq_of_cubic hG hH
  have hholG := OMA.P_mo_480878.holographic_mod4 G hG
  have hholH := OMA.P_mo_480878.holographic_mod4 H hH
  have hmul : (1 + Polynomial.X) ^ (OMA.S_mo_480878.edges G).card *
      OMA.P_mo_480878.matchingPoly4 G =
      (1 + Polynomial.X) ^ (OMA.S_mo_480878.edges G).card *
      OMA.P_mo_480878.matchingPoly4 H := by
    rw [hholG, hm, hholH, heven]
  have hmp : OMA.P_mo_480878.matchingPoly4 G = OMA.P_mo_480878.matchingPoly4 H :=
    OMA.P_mo_480878.cancel_one_add_X_pow _ _ _ hmul
  have hc : ((OMA.S_mo_480878.matchingCount G k : ℕ) : ZMod 4) =
      ((OMA.S_mo_480878.matchingCount H k : ℕ) : ZMod 4) := by
    rw [← OMA.P_mo_480878.matchingPoly4_coeff G k, ← OMA.P_mo_480878.matchingPoly4_coeff H k, hmp]
  exact (ZMod.natCast_eq_natCast_iff' _ _ 4).mp hc
