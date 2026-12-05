import OMAStatements.S_mo_259514

namespace OMA.S_mo_259514.Pf

open OMA.S_mo_259514 MulAction Fin.NatCast

variable {n k : ℕ} {r : Fin k → ℕ}

/-- Coordinatewise action of the product of the symmetric groups on the box. -/
def Φ (r : Fin k → ℕ) : ((i : Fin k) → Equiv.Perm (Fin (r i))) →* Equiv.Perm (Box r) where
  toFun σ := Equiv.piCongrRight σ
  map_one' := by ext x i; rfl
  map_mul' σ τ := by ext x i; rfl

lemma diagGroup_eq (f : Fin n → (i : Fin k) → Equiv.Perm (Fin (r i))) :
    diagGroup f = (Subgroup.closure (Set.range f)).map (Φ r) := by
  rw [MonoidHom.map_closure, ← Set.range_comp]
  rfl

lemma coordGroup_eq (f : Fin n → (i : Fin k) → Equiv.Perm (Fin (r i))) (i : Fin k) :
    ((Pi.evalMonoidHom (fun i => Equiv.Perm (Fin (r i))) i).comp
      (Subgroup.closure (Set.range f)).subtype).range = coordGroup f i := by
  rw [MonoidHom.range_comp, Subgroup.range_subtype, MonoidHom.map_closure, ← Set.range_comp]
  rfl

lemma lcm_dvd_index (f : Fin n → (i : Fin k) → Equiv.Perm (Fin (r i))) (hf : AllTransitive f)
    (x : Box r) : Finset.univ.lcm r ∣ (stabilizer (diagGroup f) x).index := by
  set K := Subgroup.closure (Set.range f)
  let ψ : K →* diagGroup f := ((Φ r).comp K.subtype).codRestrict (diagGroup f) (fun g => by
    rw [diagGroup_eq]; exact ⟨g, g.2, rfl⟩)
  have hsurj : Function.Surjective ψ := by
    rintro ⟨h, hh⟩
    rw [diagGroup_eq] at hh
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hh
    exact ⟨⟨g, hg⟩, rfl⟩
  rw [← Subgroup.index_comap_of_surjective (stabilizer (diagGroup f) x) hsurj]
  refine Finset.lcm_dvd fun i _ => ?_
  have hT : ((stabilizer (Equiv.Perm (Fin (r i))) (x i)).comap
      ((Pi.evalMonoidHom (fun i => Equiv.Perm (Fin (r i))) i).comp K.subtype)).index = r i := by
    rw [Subgroup.index_comap, coordGroup_eq, Subgroup.relIndex]
    have : (stabilizer (Equiv.Perm (Fin (r i))) (x i)).subgroupOf (coordGroup f i)
        = stabilizer (coordGroup f i) (x i) := by
      ext g
      simp [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff, Subgroup.smul_def]
    rw [this]
    have := hf i
    rw [index_stabilizer_of_transitive, Nat.card_fin]
  rw [← hT]
  apply Subgroup.index_dvd_of_le
  intro g hg
  simp only [Subgroup.mem_comap, mem_stabilizer_iff] at hg ⊢
  exact congrFun hg i

lemma card_eq_sum (S : Subgroup (Equiv.Perm (Box r))) [Fintype (orbitRel.Quotient S (Box r))] :
    ∏ i, r i = ∑ ω : orbitRel.Quotient S (Box r), (stabilizer S ω.out).index := by
  calc ∏ i, r i = Nat.card (Box r) := by simp [Box]
    _ = Nat.card (Σ ω : orbitRel.Quotient S (Box r), orbit S ω.out) :=
        Nat.card_congr (selfEquivSigmaOrbits S (Box r))
    _ = ∑ ω : orbitRel.Quotient S (Box r), Nat.card (orbit S ω.out) := Nat.card_sigma
    _ = _ := by simp only [index_stabilizer, Nat.card_coe_set_eq]

lemma lcm_pos (hr : ∀ i, 1 ≤ r i) : 0 < Finset.univ.lcm r := by
  apply Nat.pos_of_ne_zero
  rw [Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨i, _, hi⟩
  have := hr i
  omega

lemma rot_pow_apply (m : ℕ) (a : Fin (m + 1)) (t : ℕ) : (finRotate (m + 1) ^ t) a = a + (t : Fin (m + 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply, Nat.cast_succ, add_assoc]

lemma rot_reach (m : ℕ) (hm : 1 ≤ m) (a b : Fin m) : ∃ t : ℕ, (finRotate m ^ t) a = b := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact ⟨(b - a).val, by rw [rot_pow_apply, Fin.cast_val_eq_self, add_sub_cancel]⟩

lemma rot_pow_self (m : ℕ) : finRotate m ^ m = 1 := by
  rcases m with _ | m
  · ext a
    exact a.elim0
  · ext a
    rw [rot_pow_apply]
    simp

/-- The extremal data: every generator is the rotation in every coordinate. -/
def f0 (n : ℕ) (r : Fin k → ℕ) : Fin n → (i : Fin k) → Equiv.Perm (Fin (r i)) :=
  fun _ i => finRotate (r i)

end OMA.S_mo_259514.Pf

open OMA.S_mo_259514 OMA.S_mo_259514.Pf MulAction in
theorem OMA.solution : type_of% @OMA.S_mo_259514.main := by
  intro n k hn r hr
  classical
  have hL := lcm_pos hr
  constructor
  · have hT : AllTransitive (f0 n r) := by
      intro i
      refine ⟨fun a b => ?_⟩
      obtain ⟨t, ht⟩ := rot_reach (r i) (hr i) a b
      exact ⟨⟨finRotate (r i) ^ t,
        Subgroup.pow_mem _ (show finRotate (r i) ∈ coordGroup (f0 n r) i from
          Subgroup.subset_closure ⟨⟨0, hn⟩, rfl⟩) t⟩, ht⟩
    have hc : diagGroup (f0 n r) = Subgroup.zpowers (Φ r (fun i => finRotate (r i))) := by
      rw [Subgroup.zpowers_eq_closure]
      unfold diagGroup
      congr 1
      ext g
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, rfl⟩
        rfl
      · rintro rfl
        exact ⟨⟨0, hn⟩, rfl⟩
    have hord : orderOf (Φ r (fun i => finRotate (r i))) ∣ Finset.univ.lcm r := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← map_pow]
      have : (fun i => finRotate (r i)) ^ Finset.univ.lcm r = 1 := by
        funext i
        rw [Pi.pow_apply, Pi.one_apply]
        obtain ⟨q, hq⟩ := Finset.dvd_lcm (Finset.mem_univ i) (f := r)
        rw [hq, pow_mul, rot_pow_self, one_pow]
      rw [this, map_one]
    have horb : ∀ x : Box r, (stabilizer (diagGroup (f0 n r)) x).index = Finset.univ.lcm r := by
      intro x
      apply Nat.dvd_antisymm _ (lcm_dvd_index (f0 n r) hT x)
      refine (Subgroup.index_dvd_card _).trans ?_
      rw [hc, Nat.card_zpowers]
      exact hord
    refine ⟨f0 n r, hT, ?_⟩
    unfold numOrbits
    have : Finite (orbitRel.Quotient (diagGroup (f0 n r)) (Box r)) := Quotient.finite _
    have : Fintype (orbitRel.Quotient (diagGroup (f0 n r)) (Box r)) := Fintype.ofFinite _
    rw [card_eq_sum (diagGroup (f0 n r))]
    simp only [horb, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_div_cancel _ hL,
      Nat.card_eq_fintype_card]
  · rintro m ⟨f, hf, rfl⟩
    unfold numOrbits
    have : Finite (orbitRel.Quotient (diagGroup f) (Box r)) := Quotient.finite _
    have : Fintype (orbitRel.Quotient (diagGroup f) (Box r)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.le_div_iff_mul_le hL, card_eq_sum (diagGroup f),
      ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro ω _
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (lcm_dvd_index f hf _)
