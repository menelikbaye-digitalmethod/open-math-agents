import OMAStatements.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

-- Reduction opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2 of Refuting random 3SAT-instances on $O(n)$ clauses (weak form)
-- Credit: @qma951654-ctrl
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2

open Finset
open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

theorem unsatisfied_prefix {n m M : ℕ} (le : m ≤ M)
    (I : Fin M → Fin 3 → Fin n × Bool) (a : Fin n → Bool) :
    m - numSat (fun j : Fin m => I (Fin.castLE le j)) a ≤ M - numSat I a := by
  classical
  let sat (j : Fin M) := ∃ k : Fin 3, a (I j k).1 = (I j k).2
  have h₁ := @Finset.card_filter_add_card_filter_not _ (univ : Finset (Fin m))
    (fun j => sat (Fin.castLE le j)) _ _
  have h₂ := @Finset.card_filter_add_card_filter_not _ (univ : Finset (Fin M)) sat _ _
  have inc : (univ.filter (fun j : Fin m => ¬ sat (Fin.castLE le j))).card ≤
      (univ.filter (fun j : Fin M => ¬ sat j)).card := by
    apply card_le_card_of_injOn (Fin.castLE le)
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    · exact (Fin.castLE_injective le).injOn
  simp only [card_univ,Fintype.card_fin] at h₁ h₂
  change m - (univ.filter (fun j : Fin m => sat (Fin.castLE le j))).card ≤
    M - (univ.filter sat).card
  omega

/-- Each initial sequence occurs the same number of times as a prefix. -/
theorem prefix_count {C : Type} [Fintype C] (m M : ℕ) (le : m ≤ M)
    (P : (Fin m → C) → Bool) :
    (univ.filter (fun I : Fin M → C => P (fun j => I (Fin.castLE le j)) = true)).card =
    (univ.filter (fun J : Fin m → C => P J = true)).card * Fintype.card (Fin (M-m) → C) := by
  classical
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  let e := (finSumFinEquiv.symm.arrowCongr (Equiv.refl C)).trans
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin k) C)
  have restrict (I : Fin (m+k) → C) : (e I).1 = (fun j => I (Fin.castLE le j)) := by
    funext j
    change I (finSumFinEquiv (Sum.inl j)) = _
    rw [finSumFinEquiv_apply_left]; rfl
  have h := e.sum_comp (fun p : (Fin m → C) × (Fin k → C) =>
    (if P p.1 = true then 1 else 0 : ℕ))
  simp only [restrict] at h
  rw [Fintype.sum_prod_type] at h
  change (∑ x : Fin (m+k) → C, if P (fun j => x (Fin.castLE le j)) then 1 else 0) =
    (∑ x : Fin m → C, ∑ _y : Fin k → C, (if P x then 1 else 0 : ℕ)) at h
  simp only [Finset.sum_const, card_univ, nsmul_eq_mul] at h
  rw [← Finset.mul_sum] at h
  rw [card_filter,card_filter]
  simp only [Nat.add_sub_cancel_left]
  simpa only [Nat.cast_id, mul_comm] using h

private theorem prefix_size {δ : ℚ} {d : ℕ} (hd : δ ≤ d) (n : ℕ) :
    ⌊δ*n⌋.toNat ≤ d*n := by
  rw [Int.floor_toNat]
  apply Nat.floor_le_of_le
  push_cast
  exact mul_le_mul_of_nonneg_right hd (by positivity)

private theorem error_transfer {ε δ : ℚ} {d n : ℕ} (he : 0 < ε) (hd : 0 < (d:ℚ))
    (margin : 2 ≤ ε*δ*d) (hm : 0 < ⌊δ*n⌋.toNat) :
    ((d*n:ℕ):ℚ)/(d:ℚ)^2 ≤ ε*(⌊δ*n⌋.toNat:ℚ) := by
  rw [Int.floor_toNat] at hm ⊢
  have one : (1:ℚ) ≤ ⌊δ*(n:ℚ)⌋₊ := by exact_mod_cast hm
  have floorBound := Nat.lt_floor_add_one (δ*(n:ℚ))
  have below : δ*(n:ℚ) ≤ 2*⌊δ*(n:ℚ)⌋₊ := by linarith
  have p := mul_le_mul_of_nonneg_right margin (show 0 ≤ (n:ℚ) by positivity)
  have q := mul_le_mul_of_nonneg_left below (mul_nonneg he.le hd.le)
  have h : (n:ℚ) ≤ ε*⌊δ*(n:ℚ)⌋₊*d := by nlinarith only [p,q]
  rw [div_le_iff₀ (sq_pos_of_pos hd),Nat.cast_mul]
  nlinarith only [mul_le_mul_of_nonneg_right h hd.le]

/-- An encoding lemma: preprocessing a valid integer-density input by keeping a
fixed rational-density prefix preserves polynomial time. Behavior on malformed
strings can be chosen freely. No satisfiability or hardness assumption appears. -/
def H1 : Prop :=
  ∀ (δ : ℚ) (d : ℕ), 0 < δ → δ ≤ (d:ℚ) →
  ∀ f : List Bool → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) f) →
    ∃ g : List Bool → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) g) ∧
      ∀ (n : ℕ) (I : Fin (d*n) → Fin 3 → Fin n × Bool) (le : ⌊δ*n⌋.toNat ≤ d*n),
        g (encInst I) = f (encInst (fun j : Fin ⌊δ*n⌋.toNat => I (Fin.castLE le j)))

/-- The complexity assumption is needed only along the single sequence
of integer densities d and errors 1/d². -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    ¬ ∃ g : List Bool → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) g) ∧
      (∀ (n : ℕ) (I : Fin (d*n) → Fin 3 → Fin n × Bool),
        (∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ)) → g (encInst I) = false) ∧
      (∀ᶠ n : ℕ in Filter.atTop, (1/2:ℚ)*(Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool):ℚ)
        ≤ ((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
          g (encInst I) = true)).card:ℚ))

theorem main : H1 → H2 → type_of% @OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form.main := by
  classical
  intro preprocess diagonal ε δ hε
  rintro ⟨f,poly,sound,prob⟩
  by_cases hδ : 0 < δ
  · obtain ⟨d,hd⟩ := exists_nat_gt (max (max (3:ℚ) δ) (2/(ε*δ)))
    have three : (3:ℚ) < d := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hd
    have floorLe : δ ≤ (d:ℚ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hd.le
    have dpos : 0 < (d:ℚ) := by linarith
    have margin : 2 ≤ ε*δ*d := by
      have b : 2/(ε*δ) < (d:ℚ) := (le_max_right _ _).trans_lt hd
      have := (div_lt_iff₀ (mul_pos hε hδ)).mp b
      linarith
    obtain ⟨g,pg,agree⟩ := preprocess δ d hδ floorLe f poly
    apply diagonal d (by exact_mod_cast three.le)
    refine ⟨g,pg,?_,?_⟩
    · intro n I good
      let m := ⌊δ*n⌋.toNat
      have le : m ≤ d*n := prefix_size floorLe n
      rw [agree n I le]
      apply sound
      obtain ⟨a,ha⟩ := good
      refine ⟨a,?_⟩
      change (1-ε)*(m:ℚ) ≤ _
      by_cases hz : m=0
      · simp [hz]
      · have hp := unsatisfied_prefix le I a
        have size1 : numSat (fun j : Fin m => I (Fin.castLE le j)) a ≤ m :=
          (Finset.card_filter_le _ _).trans_eq (by simp)
        have size2 : numSat I a ≤ d*n :=
          (Finset.card_filter_le _ _).trans_eq (by simp)
        have full : (m:ℚ) - numSat (fun j : Fin m => I (Fin.castLE le j)) a ≤
                ((d*n:ℕ):ℚ)-numSat I a := by
          exact_mod_cast (show (m - numSat (fun j : Fin m => I (Fin.castLE le j)) a:ℕ) ≤
            d*n-numSat I a from hp)
        have err := error_transfer (d:=d) (n:=n) hε dpos margin (Nat.pos_of_ne_zero hz)
        change ((d*n:ℕ):ℚ)/(d:ℚ)^2 ≤ ε*m at err
        linarith [show (1-1/(d:ℚ)^2)*((d*n:ℕ):ℚ) =
          ((d*n:ℕ):ℚ)-((d*n:ℕ):ℚ)/(d:ℚ)^2 by ring]
    · filter_upwards [prob] with n hn
      let m := ⌊δ*n⌋.toNat
      have le : m ≤ d*n := prefix_size floorLe n
      let C := Fin 3 → Fin n × Bool
      let P := fun J : Fin m → C => f (encInst J)
      have eq : (fun I : Fin (d*n) → C => g (encInst I)) =
          (fun I => P (fun j : Fin m => I (Fin.castLE le j))) := funext (fun I => agree n I le)
      simp_rw [show ∀ I : Fin (d*n) → C, g (encInst I) = P (fun j : Fin m => I (Fin.castLE le j))
        from fun I => congrFun eq I]
      rw [prefix_count m (d*n) le P]
      have card : Fintype.card (Fin (d*n) → C) =
          Fintype.card (Fin m → C)*Fintype.card (Fin (d*n-m) → C) := by
        simp only [Fintype.card_fun,Fintype.card_fin,← pow_add,Nat.add_sub_of_le le]
      change (1/2:ℚ)*(Fintype.card (Fin (d*n) → C):ℚ) ≤ _
      rw [card,Nat.cast_mul,Nat.cast_mul]
      change (1/2:ℚ)*(Fintype.card (Fin m → C):ℚ) ≤
        ((Finset.univ.filter (fun I => P I=true)).card:ℚ) at hn
      linarith only [mul_le_mul_of_nonneg_right hn (show (0:ℚ) ≤ Fintype.card (Fin (d*n-m) → C) by positivity)]
  · obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp prob
    let n := max N 1
    have zero : ⌊δ*n⌋.toNat=0 := by
      rw [Int.floor_toNat]; exact Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hδ) (by positivity))
    have always (I : Fin ⌊δ*n⌋.toNat → Fin 3 → Fin n × Bool) : f (encInst I)=false := by
      apply sound; refine ⟨fun _ => false,?_⟩
      simp only [zero,Nat.cast_zero,mul_zero]; positivity
    have empty : (Finset.univ.filter (fun I : Fin ⌊δ*n⌋.toNat → Fin 3 → Fin n × Bool => f (encInst I)=true)) = ∅ := by
      exact Finset.filter_eq_empty_iff.mpr (fun I _ h => by simpa [always I] using h)
    have q := hN n (le_max_left _ _)
    rw [empty,Finset.card_empty] at q
    norm_num [zero] at q

end OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2
