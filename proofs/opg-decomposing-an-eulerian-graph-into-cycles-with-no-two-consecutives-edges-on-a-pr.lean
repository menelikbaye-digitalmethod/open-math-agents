import OMAStatements.S_opg_decomposing_an_eulerian_graph_into_cycles_with_no_two_consecutives_edges_on_a_pr

/-!
Proof of Sabidussi's compatibility conjecture via an edge 4-coloring into `ZMod 2 × ZMod 2`
constructed using the Chevalley-Warning theorem over `ZMod 2`.
-/

namespace SabidussiProof

open OMA.S_opg_decomposing_an_eulerian_graph_into_cycles_with_no_two_consecutives_edges_on_a_pr

abbrev F4 := ZMod 2 × ZMod 2

/-- Multiplication on `ZMod 2 × ZMod 2` corresponding to `F_2[ω] / (ω^2 + ω + 1)`. -/
def mulF4 (x y : F4) : F4 :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

lemma mulF4_zero_left (y : F4) : mulF4 0 y = 0 := by
  fin_cases y <;> decide

lemma mulF4_zero_right (x : F4) : mulF4 x 0 = 0 := by
  fin_cases x <;> decide

lemma mulF4_add_right (x y z : F4) : mulF4 x (y + z) = mulF4 x y + mulF4 x z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

lemma mulF4_eq_zero_iff (x y : F4) : mulF4 x y = 0 ↔ x = 0 ∨ y = 0 := by
  fin_cases x <;> fin_cases y <;> decide

lemma f4_add_self (x : F4) : x + x = 0 := by
  fin_cases x <;> decide

lemma f4_eq_of_add_eq_zero {x y : F4} (h : x + y = 0) : x = y := by
  fin_cases x <;> fin_cases y <;> revert h <;> decide

lemma f4_indicator (c α : F4) :
    (if c = α then (1 : ZMod 2) else 0) =
      c.1 * c.2 + (α.2 + 1) * c.1 + (α.1 + 1) * c.2 + (α.1 + 1) * (α.2 + 1) := by
  fin_cases c <;> fin_cases α <;> decide

lemma mulF4_sum_right (x : F4) {ι : Type*} (s : Finset ι) (f : ι → F4) :
    mulF4 x (∑ i ∈ s, f i) = ∑ i ∈ s, mulF4 x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mulF4_zero_right]
  | insert a s ha ih => simp [Finset.sum_insert ha, mulF4_add_right, ih]

/-- Every finite set of size at least 2 admits a nonzero `F4`-weighting summing to `0`. -/
lemma exists_local_pattern {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (s : Finset α), s.card = k → 2 ≤ k →
      ∃ π : α → F4, (∀ i ∈ s, π i ≠ 0) ∧ ∑ i ∈ s, π i = 0
  | k, s, hk, hk2 => by
    rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hk4
    · rw [Finset.card_eq_two] at hk
      rcases hk with ⟨a, b, hab, rfl⟩
      refine ⟨fun _ => (1, 0), ?_, ?_⟩
      · intro _ _; exact (by decide : ((1, 0) : F4) ≠ 0)
      · rw [Finset.sum_pair hab]; decide
    · rw [Finset.card_eq_three] at hk
      rcases hk with ⟨a, b, c, hab, hac, hbc, rfl⟩
      refine ⟨fun x => if x = a then (1, 0) else if x = b then (0, 1) else (1, 1), ?_, ?_⟩
      · intro i _
        dsimp only
        split_ifs <;> decide
      · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
        simp only [ite_true, hab.symm, ite_false, hac.symm, hbc.symm]
        decide
    · have ha_ex : s.Nonempty := Finset.card_pos.mp (by omega)
      rcases ha_ex with ⟨a, ha⟩
      have hb_ex : (s.erase a).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ha]
        omega
      rcases hb_ex with ⟨b, hb⟩
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      let s' := (s.erase a).erase b
      have hs'card : s'.card = k - 2 := by
        rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, hk]
        omega
      have hge2 : 2 ≤ k - 2 := by omega
      obtain ⟨π', hπ'_ne, hπ'_sum⟩ := exists_local_pattern (k - 2) s' hs'card hge2
      refine ⟨fun x => if x = a ∨ x = b then (1, 0) else π' x, ?_, ?_⟩
      · intro i hi
        by_cases hiab : i = a ∨ i = b
        · simp only [hiab, ite_true]; decide
        · simp only [hiab, ite_false]
          apply hπ'_ne
          rw [Finset.mem_erase, Finset.mem_erase]
          push Not at hiab
          exact ⟨hiab.2, hiab.1, hi⟩
      · have hs_eq : s = insert a (insert b s') := by
          ext x
          simp only [s', Finset.mem_insert, Finset.mem_erase]
          constructor
          · intro hx
            by_cases hxa : x = a
            · exact Or.inl hxa
            · by_cases hxb : x = b
              · exact Or.inr (Or.inl hxb)
              · exact Or.inr (Or.inr ⟨hxb, hxa, hx⟩)
          · rintro (rfl | rfl | ⟨_, _, hx⟩)
            · exact ha
            · exact Finset.erase_subset _ _ hb
            · exact hx
        have ha_not : a ∉ insert b s' := by
          simp [s', hab]
        have hb_not : b ∉ s' := by simp [s']
        rw [hs_eq, Finset.sum_insert ha_not, Finset.sum_insert hb_not]
        have hsum_s' :
            ∑ x ∈ s', (if x = a ∨ x = b then ((1, 0) : F4) else π' x) = ∑ x ∈ s', π' x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxa : x ≠ a := fun h => by subst h; simp [s'] at hx
          have hxb : x ≠ b := fun h => by subst h; simp [s'] at hx
          simp [hxa, hxb]
        rw [hsum_s', hπ'_sum, add_zero]
        simp only [true_or, or_true, ite_true]
        decide

section Tour

variable {V E : Type} {ends : E → Sym2 V} {n : ℕ} {τ : Fin (n + 1) ≃ E} {w : Fin (n + 1) → V}

lemma hw_ne (hnd : ∀ e, ¬ (ends e).IsDiag)
    (hends : ∀ i, ends (τ i) = s(w i, w (finRotate (n + 1) i)))
    (i : Fin (n + 1)) : w i ≠ w (finRotate (n + 1) i) := by
  intro h
  apply hnd (τ i)
  rw [hends i, h]
  simp

lemma mem_ends_iff (hends : ∀ i, ends (τ i) = s(w i, w (finRotate (n + 1) i)))
    (v : V) (i : Fin (n + 1)) :
    v ∈ ends (τ i) ↔ w i = v ∨ w (finRotate (n + 1) i) = v := by
  rw [hends i, Sym2.mem_iff]
  tauto

lemma sum_incident_eq [Fintype E] [DecidableEq V] [DecidableEq E]
    {M : Type*} [AddCommMonoid M]
    (hnd : ∀ e, ¬ (ends e).IsDiag)
    (hends : ∀ i, ends (τ i) = s(w i, w (finRotate (n + 1) i)))
    (v : V) (f : Fin (n + 1) → M) :
    ∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), f (τ.symm e) =
      ∑ j ∈ Finset.univ.filter (fun j => w j = v), (f j + f ((finRotate (n + 1)).symm j)) := by
  rw [Finset.sum_filter]
  rw [← Equiv.sum_comp τ (fun e => if v ∈ ends e then f (τ.symm e) else 0)]
  have hsplit : ∀ i : Fin (n + 1),
      (if v ∈ ends (τ i) then f (τ.symm (τ i)) else 0) =
        (if w i = v then f i else 0) + (if w (finRotate (n + 1) i) = v then f i else 0) := by
    intro i
    rw [τ.symm_apply_apply]
    have hmem := mem_ends_iff hends v i
    have hne := hw_ne hnd hends i
    by_cases h1 : w i = v <;> by_cases h2 : w (finRotate (n + 1) i) = v
    · exact absurd (h1.trans h2.symm) hne
    · have hv : v ∈ ends (τ i) := hmem.mpr (Or.inl h1)
      simp only [hv, h1, h2, ↓reduceIte, add_zero]
    · have hv : v ∈ ends (τ i) := hmem.mpr (Or.inr h2)
      simp only [hv, h1, h2, ↓reduceIte, zero_add]
    · have hv : v ∉ ends (τ i) := fun h => by rcases hmem.mp h with h | h <;> contradiction
      simp only [hv, h1, h2, ↓reduceIte, add_zero]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hrot :
      (∑ i : Fin (n + 1), if w (finRotate (n + 1) i) = v then f i else 0) =
        ∑ j : Fin (n + 1), if w j = v then f ((finRotate (n + 1)).symm j) else 0 := by
    rw [← Equiv.sum_comp (finRotate (n + 1)).symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  rw [hrot, ← Finset.sum_add_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : w j = v <;> simp [hj]

lemma card_incident_eq_two_mul_visits [Fintype E] [DecidableEq V] [DecidableEq E]
    (hnd : ∀ e, ¬ (ends e).IsDiag)
    (hends : ∀ i, ends (τ i) = s(w i, w (finRotate (n + 1) i)))
    (v : V) :
    (Finset.univ.filter fun e => v ∈ ends e).card =
      2 * (Finset.univ.filter fun j => w j = v).card := by
  have h := sum_incident_eq hnd hends v (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  omega

lemma hvisit_ge_two [Fintype E] [DecidableEq V] [DecidableEq E]
    (hnd : ∀ e, ¬ (ends e).IsDiag)
    (hdeg : ∀ v, 4 ≤ (Finset.univ.filter fun e => v ∈ ends e).card)
    (hends : ∀ i, ends (τ i) = s(w i, w (finRotate (n + 1) i)))
    (v : V) :
    2 ≤ (Finset.univ.filter fun j => w j = v).card := by
  have h1 := card_incident_eq_two_mul_visits hnd hends v
  have h2 := hdeg v
  omega

lemma hdeg_even [Fintype E] [DecidableEq V] [DecidableEq E]
    (hnd : ∀ e, ¬ (ends e).IsDiag)
    (hends : ∀ i, ends (τ i) = s(w i, w (finRotate (n + 1) i)))
    (v : V) :
    Even (Finset.univ.filter fun e => v ∈ ends e).card := by
  rw [card_incident_eq_two_mul_visits hnd hends v]
  exact even_two_mul _

lemma sum_vertices_pair_eq_zero [Fintype V] [DecidableEq V]
    (w : Fin (n + 1) → V) (f : Fin (n + 1) → ZMod 2) :
    ∑ v : V, ∑ j ∈ Finset.univ.filter (fun j => w j = v),
      (f j + f ((finRotate (n + 1)).symm j)) = 0 := by
  have hfib :
      (∑ v : V, ∑ j ∈ Finset.univ.filter (fun j => w j = v),
        (f j + f ((finRotate (n + 1)).symm j))) =
        ∑ j : Fin (n + 1), (f j + f ((finRotate (n + 1)).symm j)) :=
    Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_univ (w j)) _
  rw [hfib, Finset.sum_add_distrib]
  have hrot :
      (∑ j : Fin (n + 1), f ((finRotate (n + 1)).symm j)) = ∑ j : Fin (n + 1), f j :=
    Equiv.sum_comp (finRotate (n + 1)).symm f
  rw [hrot]
  have htwo : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> decide
  rw [← Finset.sum_add_distrib]
  simp [htwo]

noncomputable def vertexPi [Fintype E] [DecidableEq V] [DecidableEq E]
    (hnd : ∀ e, ¬ (ends e).IsDiag)
    (hdeg : ∀ v, 4 ≤ (Finset.univ.filter fun e => v ∈ ends e).card)
    (hends : ∀ i, ends (τ i) = s(w i, w (finRotate (n + 1) i)))
    (v : V) : Fin (n + 1) → F4 :=
  Classical.choose
    (exists_local_pattern
      (Finset.univ.filter fun i : Fin (n + 1) => w i = v).card
      (Finset.univ.filter fun i : Fin (n + 1) => w i = v)
      rfl
      (hvisit_ge_two hnd hdeg hends v))

noncomputable def choosePi [Fintype E] [DecidableEq V] [DecidableEq E]
    (hnd : ∀ e, ¬ (ends e).IsDiag)
    (hdeg : ∀ v, 4 ≤ (Finset.univ.filter fun e => v ∈ ends e).card)
    (hends : ∀ i, ends (τ i) = s(w i, w (finRotate (n + 1) i)))
    (j : Fin (n + 1)) : F4 :=
  vertexPi hnd hdeg hends (w j) j

lemma choosePi_ne_zero [Fintype E] [DecidableEq V] [DecidableEq E]
    (hnd : ∀ e, ¬ (ends e).IsDiag)
    (hdeg : ∀ v, 4 ≤ (Finset.univ.filter fun e => v ∈ ends e).card)
    (hends : ∀ i, ends (τ i) = s(w i, w (finRotate (n + 1) i)))
    (j : Fin (n + 1)) :
    choosePi hnd hdeg hends j ≠ 0 := by
  have hspec := Classical.choose_spec
    (exists_local_pattern
      (Finset.univ.filter fun i : Fin (n + 1) => w i = w j).card
      (Finset.univ.filter fun i : Fin (n + 1) => w i = w j)
      rfl
      (hvisit_ge_two hnd hdeg hends (w j)))
  exact hspec.1 j (by simp)

lemma sum_choosePi_vertex [Fintype E] [DecidableEq V] [DecidableEq E]
    (hnd : ∀ e, ¬ (ends e).IsDiag)
    (hdeg : ∀ v, 4 ≤ (Finset.univ.filter fun e => v ∈ ends e).card)
    (hends : ∀ i, ends (τ i) = s(w i, w (finRotate (n + 1) i)))
    (v : V) :
    ∑ j ∈ Finset.univ.filter (fun j => w j = v), choosePi hnd hdeg hends j = 0 := by
  have hspec := Classical.choose_spec
    (exists_local_pattern
      (Finset.univ.filter fun i : Fin (n + 1) => w i = v).card
      (Finset.univ.filter fun i : Fin (n + 1) => w i = v)
      rfl
      (hvisit_ge_two hnd hdeg hends v))
  have hcongr :
      ∑ j ∈ Finset.univ.filter (fun j => w j = v), choosePi hnd hdeg hends j =
        ∑ j ∈ Finset.univ.filter (fun j => w j = v), vertexPi hnd hdeg hends v j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hwj : w j = v := (Finset.mem_filter.mp hj).2
    simp only [choosePi, hwj]
  rw [hcongr]
  exact hspec.2

def stepCol (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4) (lam : V → F4) (j : Fin (n + 1)) : F4 :=
  mulF4 (lam (w j)) (π j)

def col (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4) (lam : V → F4) (j : Fin (n + 1)) : F4 :=
  ∑ t ∈ Finset.Iic j, stepCol w π lam t

def Q [DecidableEq V] (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4) (lam : V → F4) (v : V) : ZMod 2 :=
  ∑ j ∈ Finset.univ.filter (fun j => w j = v),
    ((col w π lam j).1 * (col w π lam j).2 +
      (col w π lam ((finRotate (n + 1)).symm j)).1 * (col w π lam ((finRotate (n + 1)).symm j)).2)

lemma sum_stepCol_vertex [DecidableEq V] (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (hπsum : ∀ v, ∑ j ∈ Finset.univ.filter (fun j => w j = v), π j = 0)
    (lam : V → F4) (v : V) :
    ∑ j ∈ Finset.univ.filter (fun j => w j = v), stepCol w π lam j = 0 := by
  have hcongr :
      ∑ j ∈ Finset.univ.filter (fun j => w j = v), stepCol w π lam j =
        ∑ j ∈ Finset.univ.filter (fun j => w j = v), mulF4 (lam v) (π j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hwj : w j = v := (Finset.mem_filter.mp hj).2
    simp [stepCol, hwj]
  rw [hcongr, ← mulF4_sum_right, hπsum v, mulF4_zero_right]

lemma sum_stepCol_univ [Fintype V] [DecidableEq V] (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (hπsum : ∀ v, ∑ j ∈ Finset.univ.filter (fun j => w j = v), π j = 0)
    (lam : V → F4) :
    ∑ j : Fin (n + 1), stepCol w π lam j = 0 := by
  have hfib :
      (∑ v : V, ∑ j ∈ Finset.univ.filter (fun j => w j = v), stepCol w π lam j) =
        ∑ j : Fin (n + 1), stepCol w π lam j :=
    Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_univ (w j)) _
  rw [← hfib]
  refine Finset.sum_eq_zero fun v _ => sum_stepCol_vertex w π hπsum lam v

lemma col_add_prev [Fintype V] [DecidableEq V] (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (hπsum : ∀ v, ∑ j ∈ Finset.univ.filter (fun j => w j = v), π j = 0)
    (lam : V → F4) (j : Fin (n + 1)) :
    col w π lam j + col w π lam ((finRotate (n + 1)).symm j) = stepCol w π lam j := by
  rcases j with ⟨k, hk⟩
  cases k with
  | zero =>
    have hj0 : (⟨0, hk⟩ : Fin (n + 1)) = 0 := rfl
    have hIic0 : Finset.Iic (0 : Fin (n + 1)) = {0} := by
      ext t; simp
    have hprev : (finRotate (n + 1)).symm (0 : Fin (n + 1)) = Fin.last n := by
      rw [Equiv.symm_apply_eq]
      exact finRotate_last.symm
    have hIiclast : Finset.Iic (Fin.last n) = Finset.univ := by
      ext t; simp [Fin.le_last]
    rw [hj0, hprev]
    simp only [col, hIic0, Finset.sum_singleton, hIiclast]
    rw [sum_stepCol_univ w π hπsum lam, add_zero]
  | succ k =>
    let j : Fin (n + 1) := ⟨k + 1, hk⟩
    let j' : Fin (n + 1) := ⟨k, by omega⟩
    have hrot : finRotate (n + 1) j' = j := finRotate_of_lt (by omega : k < n)
    have hprev : (finRotate (n + 1)).symm j = j' := (Equiv.symm_apply_eq _).mpr hrot.symm
    have hIic : Finset.Iic j = insert j (Finset.Iic j') := by
      ext t
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, j, j']
      omega
    have hnot : j ∉ Finset.Iic j' := by
      simp only [Finset.mem_Iic, Fin.le_def, j, j']
      omega
    change col w π lam j + col w π lam ((finRotate (n + 1)).symm j) = stepCol w π lam j
    rw [hprev]
    simp only [col, hIic, Finset.sum_insert hnot]
    rw [add_assoc, f4_add_self, add_zero]

lemma Q_eq_zero_of_lam_eq_zero [Fintype V] [DecidableEq V]
    (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (hπsum : ∀ v, ∑ j ∈ Finset.univ.filter (fun j => w j = v), π j = 0)
    (lam : V → F4) (v : V) (hv : lam v = 0) :
    Q w π lam v = 0 := by
  unfold Q
  refine Finset.sum_eq_zero fun j hj => ?_
  have hwj : w j = v := (Finset.mem_filter.mp hj).2
  have hstep : stepCol w π lam j = 0 := by
    simp [stepCol, hwj, hv, mulF4_zero_left]
  have hadd := col_add_prev w π hπsum lam j
  rw [hstep] at hadd
  have heq := f4_eq_of_add_eq_zero hadd
  rw [heq]
  have htwo : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> decide
  exact htwo _

lemma sum_Q_eq_zero [Fintype V] [DecidableEq V]
    (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4) (lam : V → F4) :
    ∑ v : V, Q w π lam v = 0 :=
  sum_vertices_pair_eq_zero w (fun j => (col w π lam j).1 * (col w π lam j).2)

lemma col_ne_succ [Fintype V] [DecidableEq V]
    (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (hπne : ∀ j, π j ≠ 0)
    (hπsum : ∀ v, ∑ j ∈ Finset.univ.filter (fun j => w j = v), π j = 0)
    (lam : V → F4) (hlam : ∀ v, lam v ≠ 0) (i : Fin (n + 1)) :
    col w π lam i ≠ col w π lam (finRotate (n + 1) i) := by
  intro heq
  have hadd := col_add_prev w π hπsum lam (finRotate (n + 1) i)
  rw [Equiv.symm_apply_apply, heq, f4_add_self] at hadd
  have hzero : stepCol w π lam (finRotate (n + 1) i) = 0 := hadd.symm
  rw [stepCol, mulF4_eq_zero_iff] at hzero
  rcases hzero with h1 | h2
  · exact hlam _ h1
  · exact hπne _ h2

lemma color_class_isEven [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (hnd : ∀ e, ¬ (ends e).IsDiag)
    (hends : ∀ i, ends (τ i) = s(w i, w (finRotate (n + 1) i)))
    (π : Fin (n + 1) → F4)
    (hπsum : ∀ v, ∑ j ∈ Finset.univ.filter (fun j => w j = v), π j = 0)
    (lam : V → F4) (hQ : ∀ v, Q w π lam v = 0) (α : F4) :
    IsEven ends (Finset.univ.filter fun e => col w π lam (τ.symm e) = α) := by
  intro v
  rw [← ZMod.natCast_eq_zero_iff_even]
  let Ev := Finset.univ.filter (fun e : E => v ∈ ends e)
  have hfilter :
      (Finset.univ.filter (fun e => col w π lam (τ.symm e) = α)).filter (fun e => v ∈ ends e) =
        Ev.filter (fun e => col w π lam (τ.symm e) = α) := by
    ext e; simp [Ev, and_comm]
  rw [hfilter, Finset.card_filter, Nat.cast_sum]
  have hind : ∀ e ∈ Ev,
      ((if col w π lam (τ.symm e) = α then 1 else 0 : ℕ) : ZMod 2) =
        (col w π lam (τ.symm e)).1 * (col w π lam (τ.symm e)).2 +
          (α.2 + 1) * (col w π lam (τ.symm e)).1 +
          (α.1 + 1) * (col w π lam (τ.symm e)).2 +
          (α.1 + 1) * (α.2 + 1) := by
    intro e _
    rw [← f4_indicator (col w π lam (τ.symm e)) α]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hind]
  simp only [Finset.sum_add_distrib]
  have hquad :
      ∑ e ∈ Ev, (col w π lam (τ.symm e)).1 * (col w π lam (τ.symm e)).2 = 0 := by
    rw [sum_incident_eq hnd hends v (fun j => (col w π lam j).1 * (col w π lam j).2)]
    exact hQ v
  have hlin1 :
      ∑ e ∈ Ev, (α.2 + 1) * (col w π lam (τ.symm e)).1 = 0 := by
    rw [← Finset.mul_sum,
      sum_incident_eq hnd hends v (fun j => (col w π lam j).1)]
    have hstep :
        (∑ j ∈ Finset.univ.filter (fun j => w j = v),
          ((col w π lam j).1 + (col w π lam ((finRotate (n + 1)).symm j)).1)) =
          (∑ j ∈ Finset.univ.filter (fun j => w j = v), stepCol w π lam j).1 := by
      rw [Prod.fst_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congr_arg Prod.fst (col_add_prev w π hπsum lam j)
    rw [hstep, sum_stepCol_vertex w π hπsum lam v]
    simp
  have hlin2 :
      ∑ e ∈ Ev, (α.1 + 1) * (col w π lam (τ.symm e)).2 = 0 := by
    rw [← Finset.mul_sum,
      sum_incident_eq hnd hends v (fun j => (col w π lam j).2)]
    have hstep :
        (∑ j ∈ Finset.univ.filter (fun j => w j = v),
          ((col w π lam j).2 + (col w π lam ((finRotate (n + 1)).symm j)).2)) =
          (∑ j ∈ Finset.univ.filter (fun j => w j = v), stepCol w π lam j).2 := by
      rw [Prod.snd_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congr_arg Prod.snd (col_add_prev w π hπsum lam j)
    rw [hstep, sum_stepCol_vertex w π hπsum lam v]
    simp
  have hconst : ∑ _e ∈ Ev, (α.1 + 1) * (α.2 + 1) = 0 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hev : (Ev.card : ZMod 2) = 0 :=
      ZMod.natCast_eq_zero_iff_even.mpr (hdeg_even hnd hends v)
    rw [hev, zero_mul]
  rw [hquad, hlin1, hlin2, hconst]
  simp

section Chevalley

variable [DecidableEq V]

def decode (U : Finset V) (φ : (↥U × Bool) → ZMod 2) (v : V) : F4 :=
  if hv : v ∈ U then (φ (⟨v, hv⟩, false), φ (⟨v, hv⟩, true)) else 0

def encode (U : Finset V) (lam : V → F4) : (↥U × Bool) → ZMod 2 :=
  fun p => if p.2 then (lam p.1.1).2 else (lam p.1.1).1

lemma encode_decode (U : Finset V) (φ : (↥U × Bool) → ZMod 2) :
    encode U (decode U φ) = φ := by
  ext ⟨⟨v, hv⟩, b⟩
  cases b <;> simp [encode, decode, hv]

lemma decode_encode (U : Finset V) (lam : V → F4) (hlam : ∀ v ∉ U, lam v = 0) :
    decode U (encode U lam) = lam := by
  ext v
  · by_cases hv : v ∈ U
    · simp [decode, encode, hv]
    · simp [decode, hv, hlam v hv]
  · by_cases hv : v ∈ U
    · simp [decode, encode, hv]
    · simp [decode, hv, hlam v hv]

noncomputable def stepPoly₁ (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (U : Finset V) (j : Fin (n + 1)) : MvPolynomial (↥U × Bool) (ZMod 2) :=
  if hw : w j ∈ U then
    MvPolynomial.C (π j).1 * MvPolynomial.X (⟨w j, hw⟩, false) +
      MvPolynomial.C (π j).2 * MvPolynomial.X (⟨w j, hw⟩, true)
  else 0

noncomputable def stepPoly₂ (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (U : Finset V) (j : Fin (n + 1)) : MvPolynomial (↥U × Bool) (ZMod 2) :=
  if hw : w j ∈ U then
    MvPolynomial.C (π j).2 * MvPolynomial.X (⟨w j, hw⟩, false) +
      MvPolynomial.C ((π j).1 + (π j).2) * MvPolynomial.X (⟨w j, hw⟩, true)
  else 0

lemma totalDegree_C_mul_X_le {σ : Type*} (c : ZMod 2) (x : σ) :
    (MvPolynomial.C c * MvPolynomial.X x).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_X (R := ZMod 2) x).le

lemma totalDegree_stepPoly₁_le (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (U : Finset V) (j : Fin (n + 1)) :
    (stepPoly₁ w π U j).totalDegree ≤ 1 := by
  unfold stepPoly₁
  split_ifs
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact totalDegree_C_mul_X_le _ _
    · exact totalDegree_C_mul_X_le _ _
  · simp

lemma totalDegree_stepPoly₂_le (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (U : Finset V) (j : Fin (n + 1)) :
    (stepPoly₂ w π U j).totalDegree ≤ 1 := by
  unfold stepPoly₂
  split_ifs
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact totalDegree_C_mul_X_le _ _
    · exact totalDegree_C_mul_X_le _ _
  · simp

lemma eval_stepPoly₁ (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (U : Finset V) (φ : (↥U × Bool) → ZMod 2) (j : Fin (n + 1)) :
    MvPolynomial.eval φ (stepPoly₁ w π U j) = (stepCol w π (decode U φ) j).1 := by
  unfold stepPoly₁ stepCol mulF4 decode
  by_cases hw : w j ∈ U
  · simp only [hw, ↓reduceDIte, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    ring
  · simp only [hw, ↓reduceDIte, map_zero, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]

lemma eval_stepPoly₂ (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (U : Finset V) (φ : (↥U × Bool) → ZMod 2) (j : Fin (n + 1)) :
    MvPolynomial.eval φ (stepPoly₂ w π U j) = (stepCol w π (decode U φ) j).2 := by
  unfold stepPoly₂ stepCol mulF4 decode
  by_cases hw : w j ∈ U
  · simp only [hw, ↓reduceDIte, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    ring
  · simp only [hw, ↓reduceDIte, map_zero, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]

noncomputable def colPoly₁ (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (U : Finset V) (j : Fin (n + 1)) : MvPolynomial (↥U × Bool) (ZMod 2) :=
  ∑ t ∈ Finset.Iic j, stepPoly₁ w π U t

noncomputable def colPoly₂ (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (U : Finset V) (j : Fin (n + 1)) : MvPolynomial (↥U × Bool) (ZMod 2) :=
  ∑ t ∈ Finset.Iic j, stepPoly₂ w π U t

lemma totalDegree_colPoly₁_le (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (U : Finset V) (j : Fin (n + 1)) :
    (colPoly₁ w π U j).totalDegree ≤ 1 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun t _ => ?_
  exact totalDegree_stepPoly₁_le w π U t

lemma totalDegree_colPoly₂_le (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (U : Finset V) (j : Fin (n + 1)) :
    (colPoly₂ w π U j).totalDegree ≤ 1 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun t _ => ?_
  exact totalDegree_stepPoly₂_le w π U t

lemma eval_colPoly₁ (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (U : Finset V) (φ : (↥U × Bool) → ZMod 2) (j : Fin (n + 1)) :
    MvPolynomial.eval φ (colPoly₁ w π U j) = (col w π (decode U φ) j).1 := by
  simp only [colPoly₁, col, map_sum, Prod.fst_sum]
  refine Finset.sum_congr rfl fun t _ => eval_stepPoly₁ w π U φ t

lemma eval_colPoly₂ (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (U : Finset V) (φ : (↥U × Bool) → ZMod 2) (j : Fin (n + 1)) :
    MvPolynomial.eval φ (colPoly₂ w π U j) = (col w π (decode U φ) j).2 := by
  simp only [colPoly₂, col, map_sum, Prod.snd_sum]
  refine Finset.sum_congr rfl fun t _ => eval_stepPoly₂ w π U φ t

noncomputable def QPoly (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (U : Finset V) (v : V) : MvPolynomial (↥U × Bool) (ZMod 2) :=
  ∑ j ∈ Finset.univ.filter (fun j => w j = v),
    (colPoly₁ w π U j * colPoly₂ w π U j +
      colPoly₁ w π U ((finRotate (n + 1)).symm j) * colPoly₂ w π U ((finRotate (n + 1)).symm j))

lemma totalDegree_QPoly_le (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (U : Finset V) (v : V) :
    (QPoly w π U v).totalDegree ≤ 2 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_colPoly₁_le w π U j) (totalDegree_colPoly₂_le w π U j))
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_colPoly₁_le w π U _) (totalDegree_colPoly₂_le w π U _))

lemma eval_QPoly (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (U : Finset V) (φ : (↥U × Bool) → ZMod 2) (v : V) :
    MvPolynomial.eval φ (QPoly w π U v) = Q w π (decode U φ) v := by
  simp only [QPoly, Q, map_sum, map_add, map_mul, eval_colPoly₁, eval_colPoly₂]

lemma two_dvd_card_solutions_of_nonempty [Fintype V]
    (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (hπsum : ∀ v, ∑ j ∈ Finset.univ.filter (fun j => w j = v), π j = 0)
    (U : Finset V) (hU : U.Nonempty) :
    2 ∣ (Finset.univ.filter (fun lam : V → F4 =>
      (∀ v ∉ U, lam v = 0) ∧ ∀ v : V, Q w π lam v = 0)).card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases hU with ⟨u₀, hu₀⟩
  let U' := U.erase u₀
  have hdeg_lt :
      ∑ v ∈ U', (QPoly w π U v).totalDegree < Fintype.card (↥U × Bool) := by
    have h1 : ∑ v ∈ U', (QPoly w π U v).totalDegree ≤ ∑ _v ∈ U', 2 :=
      Finset.sum_le_sum fun v _ => totalDegree_QPoly_le w π U v
    have h2 : ∑ _v ∈ U', 2 = 2 * U'.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hcard : U'.card = U.card - 1 := Finset.card_erase_of_mem hu₀
    have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
    have hσ : Fintype.card (↥U × Bool) = 2 * U.card := by
      simp [Fintype.card_prod, Fintype.card_coe, mul_comm]
    omega
  have hdvd : 2 ∣ Fintype.card { φ : (↥U × Bool) → ZMod 2 //
      ∀ v ∈ U', MvPolynomial.eval φ (QPoly w π U v) = 0 } := by
    convert char_dvd_card_solutions_of_sum_lt (K := ZMod 2) (s := U')
      (f := QPoly w π U) 2 hdeg_lt
  have hiff : ∀ φ : (↥U × Bool) → ZMod 2,
      (∀ v ∈ U', MvPolynomial.eval φ (QPoly w π U v) = 0) ↔
        ∀ v : V, Q w π (decode U φ) v = 0 := by
    intro φ
    simp_rw [eval_QPoly]
    constructor
    · intro hφ v
      by_cases hvU : v ∈ U
      · by_cases hvu : v = u₀
        · subst hvu
          have hsum := sum_Q_eq_zero w π (decode U φ)
          have hsplit : ∑ x : V, Q w π (decode U φ) x =
              Q w π (decode U φ) v + ∑ x ∈ Finset.univ.erase v, Q w π (decode U φ) x := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
          have hrest : ∑ x ∈ Finset.univ.erase v, Q w π (decode U φ) x = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
            by_cases hxU : x ∈ U
            · exact hφ x (Finset.mem_erase.mpr ⟨hxv, hxU⟩)
            · exact Q_eq_zero_of_lam_eq_zero w π hπsum (decode U φ) x (by simp [decode, hxU])
          rw [hsplit, hrest, add_zero] at hsum
          exact hsum
        · exact hφ v (Finset.mem_erase.mpr ⟨hvu, hvU⟩)
      · exact Q_eq_zero_of_lam_eq_zero w π hπsum (decode U φ) v (by simp [decode, hvU])
    · intro h v _; exact h v
  let S := Finset.univ.filter (fun lam : V → F4 =>
    (∀ v ∉ U, lam v = 0) ∧ ∀ v : V, Q w π lam v = 0)
  have heq_card :
      Fintype.card { φ : (↥U × Bool) → ZMod 2 // ∀ v ∈ U', MvPolynomial.eval φ (QPoly w π U v) = 0 } =
        S.card := by
    rw [← Fintype.card_coe S]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun ⟨φ, hφ⟩ => ⟨decode U φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (fun v hv => by simp [decode, hv]), (hiff φ).mp hφ⟩⟩
        invFun := fun ⟨lam, hlam⟩ => ⟨encode U lam, (hiff (encode U lam)).mpr (by
          have h := (Finset.mem_filter.mp hlam).2
          rw [decode_encode U lam h.1]
          exact h.2)⟩
        left_inv := fun ⟨φ, _⟩ => by ext p; exact congr_fun (encode_decode U φ) p
        right_inv := fun ⟨lam, hlam⟩ => by
          ext v
          · exact congr_arg Prod.fst (congr_fun (decode_encode U lam (Finset.mem_filter.mp hlam).2.1) v)
          · exact congr_arg Prod.snd (congr_arg (fun f => f v) (decode_encode U lam (Finset.mem_filter.mp hlam).2.1)) }
  rw [← heq_card]
  exact hdvd

lemma card_solutions_empty [Fintype V]
    (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (hπsum : ∀ v, ∑ j ∈ Finset.univ.filter (fun j => w j = v), π j = 0) :
    (Finset.univ.filter (fun lam : V → F4 =>
      (∀ v ∉ (∅ : Finset V), lam v = 0) ∧ ∀ v : V, Q w π lam v = 0)).card = 1 := by
  have hset :
      Finset.univ.filter (fun lam : V → F4 =>
        (∀ v ∉ (∅ : Finset V), lam v = 0) ∧ ∀ v : V, Q w π lam v = 0) =
        {fun _ => 0} := by
    ext lam
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty, not_false_eq_true,
      true_implies, true_and, Finset.mem_singleton]
    constructor
    · intro ⟨h0, _⟩
      ext v
      · exact congr_arg Prod.fst (h0 v)
      · exact congr_arg Prod.snd (h0 v)
    · rintro rfl
      refine ⟨fun _ => rfl, fun v => Q_eq_zero_of_lam_eq_zero w π hπsum _ v rfl⟩
  rw [hset, Finset.card_singleton]

lemma card_superset_finset [Fintype V] (A : Finset V) :
    (Finset.univ.filter (fun U : Finset V => A ⊆ U)).card = 2 ^ (Finset.univ \ A).card := by
  rw [← Finset.card_powerset (Finset.univ \ A)]
  refine Finset.card_bij (fun U _ => U \ A) ?_ ?_ ?_
  · intro U _
    rw [Finset.mem_powerset]
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
    exact hx.2
  · intro U₁ hU₁ U₂ hU₂ heq
    have h1 : A ⊆ U₁ := (Finset.mem_filter.mp hU₁).2
    have h2 : A ⊆ U₂ := (Finset.mem_filter.mp hU₂).2
    ext x
    by_cases hx : x ∈ A
    · exact ⟨fun _ => h2 hx, fun _ => h1 hx⟩
    · have : x ∈ U₁ \ A ↔ x ∈ U₂ \ A := by rw [heq]
      simpa [Finset.mem_sdiff, hx] using this
  · intro T hT
    rw [Finset.mem_powerset] at hT
    refine ⟨A ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, ?_⟩
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hnx⟩
      · exact absurd hx hnx
      · exact hx
    · intro hx
      have hnx : x ∉ A := (Finset.mem_sdiff.mp (hT hx)).2
      exact ⟨Or.inr hx, hnx⟩

lemma exists_balanced_nonzero_lam [Fintype V]
    (w : Fin (n + 1) → V) (π : Fin (n + 1) → F4)
    (hπsum : ∀ v, ∑ j ∈ Finset.univ.filter (fun j => w j = v), π j = 0) :
    ∃ lam : V → F4, (∀ v, lam v ≠ 0) ∧ ∀ v, Q w π lam v = 0 := by
  let Sol := Finset.univ.filter (fun lam : V → F4 => ∀ v : V, Q w π lam v = 0)
  let supp : (V → F4) → Finset V := fun lam => Finset.univ.filter (fun v => lam v ≠ 0)
  have hfilter_eq : ∀ U : Finset V,
      Sol.filter (fun lam => supp lam ⊆ U) =
        Finset.univ.filter (fun lam : V → F4 => (∀ v ∉ U, lam v = 0) ∧ ∀ v : V, Q w π lam v = 0) := by
    intro U
    ext lam
    simp only [Sol, supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_iff]
    constructor
    · rintro ⟨hQ, hsub⟩
      refine ⟨fun v hv => ?_, hQ⟩
      by_contra hne
      exact hv (hsub hne)
    · rintro ⟨h0, hQ⟩
      refine ⟨hQ, fun v hv => ?_⟩
      by_contra hvU
      exact hv (h0 v hvU)
  have hsum1 :
      ∑ U : Finset V, ((Sol.filter (fun lam => supp lam ⊆ U)).card : ZMod 2) = 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset V))]
    have h0 : ((Sol.filter (fun lam => supp lam ⊆ (∅ : Finset V))).card : ZMod 2) = 1 := by
      rw [hfilter_eq ∅, card_solutions_empty w π hπsum]
      simp
    have hrest :
        ∑ U ∈ Finset.univ.erase (∅ : Finset V),
          ((Sol.filter (fun lam => supp lam ⊆ U)).card : ZMod 2) = 0 := by
      refine Finset.sum_eq_zero fun U hU => ?_
      have hne : U ≠ ∅ := (Finset.mem_erase.mp hU).1
      rw [hfilter_eq U, ZMod.natCast_eq_zero_iff_even, even_iff_two_dvd]
      exact two_dvd_card_solutions_of_nonempty w π hπsum U (Finset.nonempty_iff_ne_empty.mpr hne)
    rw [h0, hrest, add_zero]
  have hsum2 :
      ∑ U : Finset V, ((Sol.filter (fun lam => supp lam ⊆ U)).card : ZMod 2) =
        ∑ lam ∈ Sol, if supp lam = Finset.univ then (1 : ZMod 2) else 0 := by
    calc
      ∑ U : Finset V, ((Sol.filter (fun lam => supp lam ⊆ U)).card : ZMod 2)
          = ∑ U : Finset V, ∑ lam ∈ Sol, if supp lam ⊆ U then (1 : ZMod 2) else 0 := by
            refine Finset.sum_congr rfl fun U _ => ?_
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun lam _ => ?_
            split_ifs <;> simp
      _ = ∑ lam ∈ Sol, ∑ U : Finset V, if supp lam ⊆ U then (1 : ZMod 2) else 0 := Finset.sum_comm
      _ = ∑ lam ∈ Sol, ((Finset.univ.filter (fun U : Finset V => supp lam ⊆ U)).card : ZMod 2) := by
            refine Finset.sum_congr rfl fun lam _ => ?_
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun U _ => ?_
            split_ifs <;> simp
      _ = ∑ lam ∈ Sol, if supp lam = Finset.univ then (1 : ZMod 2) else 0 := by
            refine Finset.sum_congr rfl fun lam _ => ?_
            rw [card_superset_finset (supp lam)]
            by_cases hfull : supp lam = Finset.univ
            · simp [hfull]
            · have hne : (Finset.univ \ supp lam).Nonempty := by
                rw [Finset.sdiff_nonempty]
                intro hsub
                exact hfull (Finset.eq_univ_of_forall fun v => hsub (Finset.mem_univ v))
              have hpos : 0 < (Finset.univ \ supp lam).card := Finset.card_pos.mpr hne
              have hdvd : 2 ∣ 2 ^ (Finset.univ \ supp lam).card := dvd_pow_self 2 hpos.ne'
              have hzero : ((2 ^ (Finset.univ \ supp lam).card : ℕ) : ZMod 2) = 0 :=
                ZMod.natCast_eq_zero_iff_even.mpr (even_iff_two_dvd.mpr hdvd)
              simp [hfull, hzero]
  have hne_zero : (∑ lam ∈ Sol, if supp lam = Finset.univ then (1 : ZMod 2) else 0) ≠ 0 := by
    rw [← hsum2, hsum1]
    decide
  have hex : ∃ lam ∈ Sol, (if supp lam = Finset.univ then (1 : ZMod 2) else 0) ≠ 0 := by
    by_contra h
    push Not at h
    exact hne_zero (Finset.sum_eq_zero h)
  rcases hex with ⟨lam, hlamSol, hlamSupp⟩
  have hfull : supp lam = Finset.univ := by
    by_contra hne
    simp [hne] at hlamSupp
  refine ⟨lam, fun v => ?_, (Finset.mem_filter.mp hlamSol).2⟩
  have hv : v ∈ supp lam := by rw [hfull]; exact Finset.mem_univ v
  exact (Finset.mem_filter.mp hv).2

end Chevalley

end Tour

/-- Every even edge set can be partitioned into minimal nonempty even sets (`IsCycle`). -/
lemma even_decomp_cycles {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (S : Finset E) (hS : IsEven ends S) :
    ∃ P : Finset (Finset E), (∀ C ∈ P, IsCycle ends C) ∧ (∀ C ∈ P, C ⊆ S) ∧
      (∀ e ∈ S, ∃! C, C ∈ P ∧ e ∈ C) := by
  classical
  by_cases hS_empty : S = ∅
  · subst hS_empty
    exact ⟨∅, by simp, by simp, by simp⟩
  · have hS_pos : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
    let F := S.powerset.filter (fun C => C.Nonempty ∧ IsEven ends C)
    have hSF : S ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hS_pos, hS⟩
    obtain ⟨C, hCF, hCmin⟩ := Finset.exists_min_image F Finset.card ⟨S, hSF⟩
    have hCF' := Finset.mem_filter.mp hCF
    have hCS : C ⊆ S := Finset.mem_powerset.mp hCF'.1
    have hCne : C.Nonempty := hCF'.2.1
    have hCeven : IsEven ends C := hCF'.2.2
    have hCcycle : IsCycle ends C := by
      refine ⟨hCne, hCeven, fun C' hC'C hC'ne hC'even => ?_⟩
      have hC'F : C' ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hC'C.trans hCS), hC'ne, hC'even⟩
      exact Finset.eq_of_subset_of_card_le hC'C (hCmin C' hC'F)
    have hSdiffEven : IsEven ends (S \ C) := by
      intro v
      have hfilt : (S \ C).filter (fun e => v ∈ ends e) =
          S.filter (fun e => v ∈ ends e) \ C.filter (fun e => v ∈ ends e) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
      have hsub : C.filter (fun e => v ∈ ends e) ⊆ S.filter (fun e => v ∈ ends e) :=
        Finset.filter_subset_filter _ hCS
      rw [hfilt, Finset.card_sdiff_of_subset hsub]
      rcases hS v with ⟨m, hm⟩
      rcases hCeven v with ⟨n, hn⟩
      have hle : (C.filter fun e => v ∈ ends e).card ≤ (S.filter fun e => v ∈ ends e).card :=
        Finset.card_le_card hsub
      refine ⟨m - n, ?_⟩
      omega
    have hdiff_card : (S \ C).card < S.card := by
      rw [Finset.card_sdiff_of_subset hCS]
      have hCpos : 0 < C.card := Finset.card_pos.mpr hCne
      have hC_le : C.card ≤ S.card := Finset.card_le_card hCS
      omega
    obtain ⟨P', hP'cyc, hP'sub, hP'uniq⟩ :=
      even_decomp_cycles ends (S \ C) hSdiffEven
    refine ⟨insert C P', ?_, ?_, ?_⟩
    · intro D hD
      rcases Finset.mem_insert.mp hD with rfl | hDP'
      · exact hCcycle
      · exact hP'cyc D hDP'
    · intro D hD
      rcases Finset.mem_insert.mp hD with rfl | hDP'
      · exact hCS
      · exact (hP'sub D hDP').trans Finset.sdiff_subset
    · intro e heS
      by_cases heC : e ∈ C
      · refine ⟨C, ⟨Finset.mem_insert_self C P', heC⟩, ?_⟩
        rintro D ⟨hDP, heD⟩
        rcases Finset.mem_insert.mp hDP with rfl | hDP'
        · rfl
        · have heSC : e ∈ S \ C := hP'sub D hDP' heD
          exact absurd heC (Finset.mem_sdiff.mp heSC).2
      · have heSC : e ∈ S \ C := Finset.mem_sdiff.mpr ⟨heS, heC⟩
        obtain ⟨D, ⟨hDP', heD⟩, hDuniq⟩ := hP'uniq e heSC
        refine ⟨D, ⟨Finset.mem_insert_of_mem hDP', heD⟩, ?_⟩
        rintro D' ⟨hD'P, heD'⟩
        rcases Finset.mem_insert.mp hD'P with rfl | hD'P'
        · exact absurd heD' heC
        · exact hDuniq D' ⟨hD'P', heD'⟩
termination_by S.card

end SabidussiProof

open OMA.S_opg_decomposing_an_eulerian_graph_into_cycles_with_no_two_consecutives_edges_on_a_pr in
theorem OMA.solution :
    type_of% @OMA.S_opg_decomposing_an_eulerian_graph_into_cycles_with_no_two_consecutives_edges_on_a_pr.main := by
  intro V E _ _ _ _ ends hnd hdeg m τ w hends
  cases m with
  | zero =>
    refine ⟨∅, by simp, fun e => Fin.elim0 (τ.symm e), by simp⟩
  | succ n =>
    let π := SabidussiProof.choosePi hnd hdeg hends
    have hπne : ∀ j, π j ≠ 0 := SabidussiProof.choosePi_ne_zero hnd hdeg hends
    have hπsum : ∀ v, ∑ j ∈ Finset.univ.filter (fun j => w j = v), π j = 0 :=
      SabidussiProof.sum_choosePi_vertex hnd hdeg hends
    obtain ⟨lam, hlam_ne, hQ⟩ := SabidussiProof.exists_balanced_nonzero_lam w π hπsum
    let c : Fin (n + 1) → SabidussiProof.F4 := SabidussiProof.col w π lam
    have hc_ne : ∀ i, c i ≠ c (finRotate (n + 1) i) :=
      SabidussiProof.col_ne_succ w π hπne hπsum lam hlam_ne
    have hcolor_even : ∀ α : SabidussiProof.F4,
        IsEven ends (Finset.univ.filter fun e => c (τ.symm e) = α) :=
      SabidussiProof.color_class_isEven hnd hends π hπsum lam hQ
    have hdecomp : ∀ α : SabidussiProof.F4,
        ∃ Pα : Finset (Finset E), (∀ C ∈ Pα, IsCycle ends C) ∧
          (∀ C ∈ Pα, C ⊆ Finset.univ.filter fun e => c (τ.symm e) = α) ∧
          (∀ e ∈ Finset.univ.filter (fun e => c (τ.symm e) = α), ∃! C, C ∈ Pα ∧ e ∈ C) :=
      fun α => SabidussiProof.even_decomp_cycles ends _ (hcolor_even α)
    let Pα : SabidussiProof.F4 → Finset (Finset E) := fun α => Classical.choose (hdecomp α)
    have hPα : ∀ α, (∀ C ∈ Pα α, IsCycle ends C) ∧
        (∀ C ∈ Pα α, C ⊆ Finset.univ.filter fun e => c (τ.symm e) = α) ∧
        (∀ e ∈ Finset.univ.filter (fun e => c (τ.symm e) = α), ∃! C, C ∈ Pα α ∧ e ∈ C) :=
      fun α => Classical.choose_spec (hdecomp α)
    refine ⟨Finset.univ.biUnion Pα, ?_, ?_, ?_⟩
    · intro C hC
      rw [Finset.mem_biUnion] at hC
      rcases hC with ⟨α, _, hCα⟩
      exact (hPα α).1 C hCα
    · intro e
      let α := c (τ.symm e)
      have heα : e ∈ Finset.univ.filter (fun e => c (τ.symm e) = α) := by simp [α]
      obtain ⟨C, ⟨hCPα, heC⟩, hCuniq⟩ := (hPα α).2.2 e heα
      refine ⟨C, ⟨Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α, hCPα⟩, heC⟩, ?_⟩
      rintro D ⟨hDP, heD⟩
      rw [Finset.mem_biUnion] at hDP
      rcases hDP with ⟨β, _, hDPβ⟩
      have heβ : e ∈ Finset.univ.filter (fun e => c (τ.symm e) = β) := (hPα β).2.1 D hDPβ heD
      have hβα : β = α := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heβ
        exact heβ.symm
      subst hβα
      exact hCuniq D ⟨hDPβ, heD⟩
    · intro C hC i ⟨hi1, hi2⟩
      rw [Finset.mem_biUnion] at hC
      rcases hC with ⟨α, _, hCα⟩
      have hsub := (hPα α).2.1 C hCα
      have h1 : c i = α := by
        have := hsub hi1
        simpa using this
      have h2 : c (finRotate (n + 1) i) = α := by
        have := hsub hi2
        simpa using this
      exact hc_ne i (h1.trans h2.symm)
