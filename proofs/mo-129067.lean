import OMAStatements.S_mo_129067

namespace OMA.S_mo_129067

noncomputable section

open Matrix
variable {K : Type*} [Field K]

def tensorHom {n : ℕ+} (k : ℕ+) : Mat K n →+* Matrix (Fin (n : ℕ) × Fin (k : ℕ)) (Fin (n : ℕ) × Fin (k : ℕ)) K where
  toFun A := kronecker A (1 : Mat K k)
  map_one' := one_kronecker_one
  map_zero' := zero_kronecker _
  map_add' _ _ := add_kronecker ..
  map_mul' A B := by simpa using mul_kronecker_mul A B (1 : Mat K k) 1

def ampHom {n : ℕ+} (k : ℕ+) : Mat K n →+* Mat K (n*k) :=
  (reindexRingEquiv K finProdFinEquiv).toRingHom.comp (tensorHom k)

lemma factor_units {n : ℕ+} (A : Mat K n) : ∃ (V U : (Mat K n)ˣ) (d : Fin (n : ℕ) → K),
    A = V.val * diagonal d * U.val := by
  obtain ⟨L, R, d, h⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  let unitOf (l : List (TransvectionStruct (Fin (n : ℕ)) K)) : (Mat K n)ˣ :=
    ⟨_, _, TransvectionStruct.prod_mul_reverse_inv_prod l, TransvectionStruct.reverse_inv_prod_mul_prod l⟩
  exact ⟨unitOf L, unitOf R, d, h⟩

lemma rank_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι] {V U : Matrix ι ι K}
    (hV : IsUnit V) (hU : IsUnit U) (A : Matrix ι ι K) :
    (V * A * U).rank = A.rank := by
  rw [rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 hU),
    rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 hV)]

lemma amp_rank {n : ℕ+} (k : ℕ+) (A : Mat K n) :
    (ampHom k A).rank = A.rank * (k : ℕ) := by
  classical
  change ((kronecker A (1 : Mat K k)).reindex _ _).rank = _
  erw [rank_reindex]
  change (tensorHom k A).rank = _
  obtain ⟨V, U, d, rfl⟩ := factor_units A
  rw [map_mul, map_mul, rank_sandwich (V.isUnit.map _) (U.isUnit.map _),
    rank_sandwich V.isUnit U.isUnit]
  change (kronecker (diagonal d) (1 : Mat K k)).rank = _
  rw [kronecker, ← diagonal_one, diagonal_kronecker_diagonal]
  simp only [mul_one, rank_diagonal]
  calc
    _ = Fintype.card ({i // d i ≠ 0} × Fin (k : ℕ)) :=
      Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun i => d i ≠ 0))
    _ = _ := by rw [Fintype.card_prod, Fintype.card_fin]

lemma amp_dist {n : ℕ+} (k : ℕ+) (A B : Mat K n) :
    rankDist (amplify k A) (amplify k B) = rankDist A B := by
  change ((ampHom k A - ampHom k B).rank : ℝ) / ((n*k : ℕ+) : ℕ) = _
  rw [← map_sub, amp_rank]
  simp [rankDist, PNat.mul_coe, Nat.cast_mul, mul_div_mul_right, k.ne_zero]

lemma unit_iso {n : ℕ+} (U : (Mat K n)ˣ) : TwoSidedIsometry U.val := by
  intro A B
  have h := (isUnit_iff_isUnit_det _).1 U.isUnit
  simp only [rankDist, ← mul_sub, ← sub_mul, rank_mul_eq_right_of_isUnit_det _ _ h,
    rank_mul_eq_left_of_isUnit_det _ _ h, and_self]

lemma rank_add_bound {n : ℕ+} (A B : Mat K n) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma rank_negate {n : ℕ+} (A : Mat K n) : (-A).rank = A.rank := by
  rw [← neg_one_mul A, rank_mul_eq_right_of_isUnit_det]
  exact (isUnit_iff_isUnit_det _).1 isUnit_one.neg

lemma rank_zero_imp {n : ℕ+} (A : Mat K n) (h : A.rank = 0) : A = 0 := by
  apply Matrix.toLin'.injective
  rw [map_zero, toLin'_apply', ← LinearMap.range_eq_bot, ← Submodule.finrank_eq_zero]
  exact h

end

noncomputable section

open Matrix
variable {K : Type*} [Field K]

/-- Positive sizes ordered by divisibility. -/
structure Size where
  dim : ℕ+

instance : Inhabited Size := ⟨⟨1⟩⟩

instance : Preorder Size where
  le i j := i.dim ∣ j.dim
  le_refl _ := dvd_refl _
  le_trans _ _ _ := dvd_trans

instance : IsDirectedOrder Size where
  directed i j := ⟨⟨i.dim * j.dim⟩, dvd_mul_right .., dvd_mul_left ..⟩

def pack {n m k : ℕ+} (h : n*k = m) :
    (Fin (n : ℕ) × Fin (k : ℕ)) ≃ Fin (m : ℕ) :=
  finProdFinEquiv.trans (finCongr (congrArg Subtype.val h))

lemma pack_val {n m k : ℕ+} (h : n*k = m) (i : Fin (n : ℕ)) (s : Fin (k : ℕ)) :
    (pack h (i,s)).val = s.val + (k : ℕ) * i.val := rfl

def spread {n m k : ℕ+} (h : n*k = m) : Mat K n →+* Mat K m :=
  (reindexRingEquiv K (pack h)).toRingHom.comp (tensorHom k)

lemma spread_at {n m k : ℕ+} (h : n*k = m) (A : Mat K n)
    (i j : Fin (n : ℕ)) (s t : Fin (k : ℕ)) :
    spread h A (pack h (i,s)) (pack h (j,t)) = if s = t then A i j else 0 := by
  change kronecker A (1 : Mat K k) ((pack h).symm _) ((pack h).symm _) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, kronecker, kronecker_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma spread_one {n : ℕ+} (A : Mat K n) : spread (mul_one n) A = A := by
  ext i j
  let z : Fin ((1 : ℕ+) : ℕ) := ⟨0, Nat.zero_lt_one⟩
  have hi (x : Fin (n : ℕ)) : pack (mul_one n) (x, z) = x := by
    apply Fin.ext
    change 0 + 1 * x.val = x.val
    simp
  exact (congrArg₂ (spread (mul_one n) A) (hi i).symm (hi j).symm).trans
    ((spread_at (mul_one n) A i j z z).trans (if_pos rfl))

/-- Two successive tensor embeddings agree with the single embedding by the product. -/
lemma spread_twice {n m l a b : ℕ+} (h : n*a = m) (g : m*b = l) (A : Mat K n) :
    spread g (spread h A) = spread ((mul_assoc n a b).symm.trans ((congrArg (· * b) h).trans g)) A := by
  let H : n*(a*b) = l := (mul_assoc n a b).symm.trans ((congrArg (· * b) h).trans g)
  have idx (i : Fin (n : ℕ)) (s : Fin (a : ℕ)) (v : Fin (b : ℕ)) :
      pack g (pack h (i,s),v) = pack H (i, finProdFinEquiv (s,v)) := by
    apply Fin.ext
    change v.val + (b : ℕ) * (s.val + (a : ℕ) * i.val) =
      v.val + (b : ℕ) * s.val + ((a : ℕ) * (b : ℕ)) * i.val
    ring
  ext x y
  obtain ⟨⟨x,v⟩, rfl⟩ := (pack g).surjective x
  obtain ⟨⟨y,w⟩, rfl⟩ := (pack g).surjective y
  obtain ⟨⟨i,s⟩, rfl⟩ := (pack h).surjective x
  obtain ⟨⟨j,t⟩, rfl⟩ := (pack h).surjective y
  change _ = spread H A _ _
  conv_rhs => rw [idx, idx, spread_at H A i j (finProdFinEquiv (s,v)) (finProdFinEquiv (t,w))]
  rw [spread_at, spread_at]
  have he : (finProdFinEquiv (s,v) = finProdFinEquiv (t,w)) ↔ s = t ∧ v = w :=
    finProdFinEquiv.injective.eq_iff.trans (Iff.of_eq (Prod.mk.injEq ..))
  split_ifs <;> first | rfl | tauto

abbrev AtSize (K : Type*) (i : Size) := Mat K i.dim

def transition (K : Type*) [Field K] (i j : Size) (h : i ≤ j) : AtSize K i →+* AtSize K j :=
  spread (Exists.choose_spec (show i.dim ∣ j.dim from h)).symm

lemma transition_spec (i j : Size) (h : i ≤ j) {k : ℕ+} (hk : i.dim*k = j.dim) :
    transition K i j h = spread hk := by
  unfold transition
  have he : (show i.dim ∣ j.dim from h).choose = k :=
    mul_left_cancel ((show i.dim ∣ j.dim from h).choose_spec.symm.trans hk.symm)
  subst k
  rfl

instance : DirectedSystem (AtSize K) (fun i j h => ⇑(transition K i j h)) where
  map_self i A := by rw [transition_spec i i _ (mul_one _)]; exact spread_one A
  map_map l m n h g A := by
    obtain ⟨a, ha⟩ := (show n.dim ∣ m.dim from h)
    obtain ⟨b, hb⟩ := (show m.dim ∣ l.dim from g)
    rw [transition_spec _ _ h ha.symm, transition_spec _ _ g hb.symm,
      transition_spec _ _ (h.trans g) (k := a*b) (by rw [← mul_assoc, ← ha, ← hb])]
    exact spread_twice ..

abbrev LimitRing (K : Type*) [Field K] := DirectLimit (AtSize K) (transition K)
def incl (K : Type*) [Field K] (n : ℕ+) : Mat K n →+* LimitRing K :=
  DirectLimit.Ring.of (AtSize K) (transition K) ⟨n⟩

lemma incl_spread {n m k : ℕ+} (h : n*k=m) (A : Mat K n) :
    incl K m (spread h A) = incl K n A := by
  let i : Size := ⟨n⟩
  let j : Size := ⟨m⟩
  have le : i ≤ j := ⟨k,h.symm⟩
  rw [← transition_spec i j le h]
  exact DirectLimit.Ring.of_f (G := AtSize K) (f := transition K) le A

end

noncomputable section

open Matrix UniformSpace
variable {K : Type*} [Field K]

def stageRank {n : ℕ+} (A : Mat K n) : ℝ := (A.rank : ℝ) / (n : ℕ)

lemma spread_stageRank {n m k : ℕ+} (h : n*k=m) (A : Mat K n) :
    stageRank (spread h A) = stageRank A := by
  subst m
  change ((ampHom k A).rank : ℝ) / ((n*k : ℕ+) : ℕ) = _
  rw [amp_rank]
  simp [stageRank, PNat.mul_coe, Nat.cast_mul, mul_div_mul_right, k.ne_zero]

/-- Normalized rank descends to the algebraic direct limit. -/
def limitRank : LimitRing K → ℝ :=
  DirectLimit.lift (transition K) (fun _ A => stageRank A) fun _ _ _ _ => (spread_stageRank ..).symm

lemma limitRank_incl {n : ℕ+} (A : Mat K n) : limitRank (incl K n A) = stageRank A := rfl

def rankNorm (K : Type*) [Field K] : AddGroupNorm (LimitRing K) where
  toFun := limitRank
  map_zero' := by
    rw [← map_zero (incl K 1), limitRank_incl, stageRank, rank_zero, Nat.cast_zero, zero_div]
  neg' := by
    intro x
    induction x using DirectLimit.induction (transition K) with
    | _ i A =>
      change limitRank (-incl K i.dim A) = _
      rw [← map_neg, limitRank_incl]
      change stageRank (-A) = stageRank A
      simp [stageRank, rank_negate]
  add_le' := by
    intro x y
    induction x, y using DirectLimit.induction₂ (transition K) with
    | _ i A B =>
      change limitRank (incl K i.dim A + incl K i.dim B) ≤ stageRank A + stageRank B
      rw [← map_add, limitRank_incl]
      unfold stageRank
      rw [← add_div, ← Nat.cast_add]
      exact div_le_div_of_nonneg_right (by exact_mod_cast rank_add_bound A B) (by positivity)
  eq_zero_of_map_eq_zero' := by
    intro x
    induction x using DirectLimit.induction (transition K) with
    | _ i A =>
      intro h
      change (A.rank : ℝ) / (i.dim : ℕ) = 0 at h
      have hn : (i.dim : ℝ) ≠ 0 := by positivity
      have hA : A.rank = 0 := by exact_mod_cast (div_eq_zero_iff.mp h).resolve_right hn
      change incl K i.dim A = 0
      rw [rank_zero_imp A hA, map_zero]

instance : NormedAddCommGroup (LimitRing K) := (rankNorm K).toNormedAddCommGroup

lemma norm_incl {n : ℕ+} (A : Mat K n) : ‖incl K n A‖ = stageRank A := rfl

lemma dist_incl {n : ℕ+} (A B : Mat K n) : dist (incl K n A) (incl K n B) = rankDist A B := by
  rw [dist_eq_norm, ← map_sub, norm_incl]
  rfl

lemma mul_contract (x y : LimitRing K) : ‖x * y‖ ≤ ‖x‖ ∧ ‖x*y‖ ≤ ‖y‖ := by
  induction x, y using DirectLimit.induction₂ (transition K) with
  | _ i A B =>
    change ‖incl K i.dim A * incl K i.dim B‖ ≤ ‖incl K i.dim A‖ ∧
      ‖incl K i.dim A * incl K i.dim B‖ ≤ ‖incl K i.dim B‖
    rw [← map_mul, norm_incl]
    change stageRank (A*B) ≤ stageRank A ∧ stageRank (A*B) ≤ stageRank B
    unfold stageRank
    constructor <;> apply div_le_div_of_nonneg_right _ (by positivity)
    · exact_mod_cast rank_mul_le_left A B
    · exact_mod_cast rank_mul_le_right A B

instance : IsTopologicalRing (LimitRing K) where
  continuous_mul := by
    apply LipschitzWith.continuous (K := 2)
    apply LipschitzWith.of_dist_le_mul
    intro p q
    calc
      dist (p.1*p.2) (q.1*q.2) ≤ dist (p.1*p.2) (q.1*p.2) + dist (q.1*p.2) (q.1*q.2) :=
        dist_triangle ..
      _ ≤ dist p.1 q.1 + dist p.2 q.2 := by
        simp only [dist_eq_norm, ← sub_mul, ← mul_sub]
        exact add_le_add (mul_contract ..).1 (mul_contract ..).2
      _ ≤ (2 : ℝ) * dist p q := by
        change _ ≤ (2 : ℝ) * max (dist p.1 q.1) (dist p.2 q.2)
        exact (add_le_add (le_max_left ..) (le_max_right ..)).trans_eq (two_mul _).symm

abbrev RankCompletion (K : Type*) [Field K] := Completion (LimitRing K)

def embed (K : Type*) [Field K] (n : ℕ+) : Mat K n →+* RankCompletion K :=
  Completion.coeRingHom.comp (incl K n)

lemma embed_dist {n : ℕ+} (A B : Mat K n) : dist (embed K n A) (embed K n B) = rankDist A B :=
  (Completion.dist_eq ..).trans (dist_incl A B)

lemma embed_spread {n m k : ℕ+} (h : n*k=m) (A : Mat K n) :
    embed K m (spread h A) = embed K n A := congrArg ((↑) : LimitRing K → Completion (LimitRing K)) (incl_spread h A)

lemma embed_dense : Dense (⋃ n : ℕ+, Set.range (embed K n)) := by
  apply (Completion.denseRange_coe (α := LimitRing K)).mono
  rintro _ ⟨x, rfl⟩
  obtain ⟨i, A, rfl⟩ := DirectLimit.exists_eq_mk (transition K) x
  exact Set.mem_iUnion.mpr ⟨i.dim, A, rfl⟩

end

noncomputable section
open UniformSpace
variable {K : Type*} [Field K]

lemma completion_contract (u x y : RankCompletion K) :
    dist (u*x) (u*y) ≤ dist x y ∧ dist (x*u) (y*u) ≤ dist x y := by
  refine Completion.induction_on₃ (p := fun u x y : RankCompletion K =>
    dist (u*x) (u*y) ≤ dist x y ∧ dist (x*u) (y*u) ≤ dist x y) u x y ?_ ?_
  · let T := RankCompletion K × RankCompletion K × RankCompletion K
    have h (f : T → ℝ) (hf : Continuous f) :
        IsClosed {p : T | f p ≤ dist p.2.1 p.2.2} :=
      isClosed_le hf (continuous_fst.comp continuous_snd |>.dist (continuous_snd.comp continuous_snd))
    exact (h (fun p => dist (p.1*p.2.1) (p.1*p.2.2)) (by fun_prop)).inter
      (h (fun p => dist (p.2.1*p.1) (p.2.2*p.1)) (by fun_prop))
  · intro a b c
    simp only [← Completion.coe_mul]
    rw [Completion.dist_eq (a*b) (a*c), Completion.dist_eq (b*a) (c*a), Completion.dist_eq b c]
    simp only [dist_eq_norm, ← mul_sub, ← sub_mul]
    exact ⟨(mul_contract ..).2, (mul_contract ..).1⟩

lemma completion_unit_iso (u : (RankCompletion K)ˣ) (x y : RankCompletion K) :
    dist (u.val*x) (u.val*y) = dist x y ∧ dist (x*u.val) (y*u.val) = dist x y := by
  obtain ⟨hl, hr⟩ := completion_contract u.val x y
  refine ⟨hl.antisymm ?_, hr.antisymm ?_⟩
  · simpa [← mul_assoc] using (completion_contract u.inv (u.val*x) (u.val*y)).1
  · simpa [mul_assoc] using (completion_contract u.inv (x*u.val) (y*u.val)).2

end

noncomputable section
open Matrix
variable (K : Type*) [Field K]

/-- The projection onto the first a coordinate axes. -/
def flag (n : ℕ+) (a : ℕ) : Mat K n :=
  diagonal (fun i => if i.val < a then 1 else 0)

lemma flag_idem (n : ℕ+) (a : ℕ) : flag K n a * flag K n a = flag K n a := by
  unfold flag
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

lemma flag_zero (n : ℕ+) : flag K n 0 = 0 := by simp [flag]

lemma flag_rank_sub {n : ℕ+} {a b : ℕ} (hab : a ≤ b) (hb : b ≤ (n : ℕ)) :
    (flag K n a - flag K n b).rank = b-a := by
  classical
  unfold flag
  rw [diagonal_sub, rank_diagonal]
  let S := {i : Fin (n : ℕ) // (if i.val < a then (1:K) else 0) -
    (if i.val < b then (1:K) else 0) ≠ 0}
  have mem (i : Fin (n : ℕ)) : ((if i.val < a then (1:K) else 0) -
      (if i.val < b then (1:K) else 0) ≠ 0) ↔ a ≤ i.val ∧ i.val < b := by
    by_cases ha : i.val < a
    · simp [ha, lt_of_lt_of_le ha hab, Nat.not_le_of_gt ha]
    · simp [ha, Nat.le_of_not_gt ha]
  let e : S ≃ Fin (b-a) :=
    { toFun := fun i => ⟨i.val.val - a, by have := (mem i.val).1 i.property; omega⟩
      invFun := fun j => ⟨⟨a+j.val, by omega⟩, (mem _).2 (by dsimp; omega)⟩
      left_inv := fun i => by
        apply Subtype.ext
        apply Fin.ext
        have := (mem i.val).1 i.property
        dsimp
        omega
      right_inv := fun j => by apply Fin.ext; dsimp; omega }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

lemma flag_dist {n : ℕ+} {a b : ℕ} (ha : a ≤ (n : ℕ)) (hb : b ≤ (n : ℕ)) :
    rankDist (flag K n a) (flag K n b) = |(a : ℝ) / (n : ℕ) - (b : ℝ) / (n : ℕ)| := by
  have ordered (i j : ℕ) (hij : i ≤ j) (hj : j ≤ (n : ℕ)) :
      rankDist (flag K n i) (flag K n j) = |(i : ℝ) / (n : ℕ) - (j : ℝ) / (n : ℕ)| := by
    rw [rankDist, flag_rank_sub K hij hj, Nat.cast_sub hij, ← sub_div, abs_div,
      abs_of_nonneg (show (0 : ℝ) ≤ (n : ℕ) by positivity), abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij)),
      neg_sub]
  rcases le_total a b with h | h
  · exact ordered a b h hb
  · rw [abs_sub_comm, ← ordered b a h ha]
    unfold rankDist
    rw [← neg_sub (flag K n b) (flag K n a), rank_negate]

lemma spread_flag {n m k : ℕ+} (h : n*k = m) (a : ℕ) :
    spread h (flag K n a) = flag K m (a * (k : ℕ)) := by
  ext x y
  obtain ⟨⟨i,s⟩,rfl⟩ := (pack h).surjective x
  obtain ⟨⟨j,t⟩,rfl⟩ := (pack h).surjective y
  rw [spread_at]
  simp only [flag, diagonal_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq, pack_val]
  have cut : s.val + (k : ℕ) * i.val < a * (k : ℕ) ↔ i.val < a := by
    constructor
    · contrapose!
      intro hi
      exact (Nat.mul_le_mul_right (k : ℕ) hi).trans (by rw [Nat.mul_comm]; omega)
    · intro hi
      calc s.val + (k : ℕ) * i.val < (i.val + 1) * (k : ℕ) := by
             rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
           _ ≤ _ := Nat.mul_le_mul_right _ hi
  by_cases hs : s = t <;> by_cases hi : i = j <;> simp [hi, hs]
  subst j
  subst t
  simp [cut]

end

noncomputable section
open Filter Topology Matrix UniformSpace
variable (K : Type*) [Field K]

/-- Embed a finite diagonal projection into the rank completion. -/
def projection (n : ℕ+) (a : ℕ) : RankCompletion K := embed K n (flag K n a)

/-- Initial coordinate projections are nested after passing to a common size. -/
lemma projection_dist {n m : ℕ+} {a b : ℕ} (ha : a ≤ (n : ℕ)) (hb : b ≤ (m : ℕ)) :
    dist (projection K n a) (projection K m b) =
      |(a : ℝ) / (n : ℕ) - (b : ℝ) / (m : ℕ)| := by
  unfold projection
  rw [← embed_spread (m := n*m) (k := m) rfl (flag K n a),
    ← embed_spread (m := n*m) (mul_comm m n) (flag K m b),
    spread_flag, spread_flag, embed_dist, flag_dist K]
  · simp only [PNat.mul_coe, Nat.cast_mul]
    congr 1
    field_simp
  · exact Nat.mul_le_mul_right _ ha
  · change b * (n : ℕ) ≤ (n : ℕ) * (m : ℕ)
    rw [Nat.mul_comm b]
    exact Nat.mul_le_mul_left _ hb

lemma projection_dist_zero {n : ℕ+} {a : ℕ} (ha : a ≤ (n : ℕ)) :
    dist (projection K n a) 0 = (a : ℝ) / (n : ℕ) := by
  have h := projection_dist K ha (show 0 ≤ (n : ℕ) by omega)
  simpa [projection, flag_zero, abs_of_nonneg (show (0:ℝ) ≤ (a:ℝ)/(n:ℕ) by positivity)] using h

/-- Approximate t by floor(t n) / n. The corresponding projections form a Cauchy sequence. -/
lemma all_ranks (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ e : RankCompletion K, e*e=e ∧ dist e 0=t := by
  let n (i : ℕ) : ℕ+ := ⟨i+1, by omega⟩
  let a (i : ℕ) := ⌊t * ((n i : ℕ) : ℝ)⌋₊
  have ha (i : ℕ) : a i ≤ (n i : ℕ) := by
    apply Nat.floor_le_of_le
    exact mul_le_of_le_one_left (by positivity) ht.2
  let f (i : ℕ) := projection K (n i) (a i)
  let r (i : ℕ) : ℝ := (a i : ℝ) / (n i : ℕ)
  have hr : Tendsto r atTop (𝓝 t) := by
    apply (tendsto_nat_floor_mul_div_atTop ht.1).comp
      (f := fun i : ℕ => ((n i : ℕ) : ℝ))
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hc : CauchySeq f := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hr.cauchySeq ε hε
    refine ⟨N, fun i hi j hj => ?_⟩
    exact (projection_dist K (ha i) (ha j)).trans_lt (hN i hi j hj)
  obtain ⟨e, he⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨e, ?_, ?_⟩
  · have hf (i : ℕ) : f i * f i = f i := by
      unfold f projection
      rw [← map_mul, flag_idem]
    exact tendsto_nhds_unique (he.mul he) (he.congr (fun i => (hf i).symm))
  · have h0 : Tendsto (fun i => dist (f i) 0) atTop (𝓝 (dist e 0)) := he.dist tendsto_const_nhds
    exact tendsto_nhds_unique h0 (hr.congr fun i => (projection_dist_zero K (ha i)).symm)

lemma small_ranks (ε : ℝ) (hε : 0 < ε) : ∃ (n : ℕ+) (A : Mat K n),
    0 < dist (embed K n A) 0 ∧ dist (embed K n A) 0 < ε := by
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
  let n : ℕ+ := ⟨i+1, by omega⟩
  refine ⟨n, flag K n 1, ?_⟩
  change 0 < dist (projection K n 1) 0 ∧ dist (projection K n 1) 0 < ε
  rw [projection_dist_zero K (show 1 ≤ (n : ℕ) from Nat.succ_pos i)]
  simp only [Nat.cast_one]
  exact ⟨by positivity, by simpa [n] using hi⟩

end

end OMA.S_mo_129067

open OMA.S_mo_129067 in
theorem OMA.solution : type_of% @OMA.S_mo_129067.main := by
  intro K inst
  refine ⟨fun _ k A B => amp_dist k A B, ?_, ?_⟩
  · intro n A
    obtain ⟨V,U,d,h⟩ := factor_units A
    exact ⟨V,U,d,h,unit_iso V,unit_iso U⟩
  · refine ⟨RankCompletion K, inferInstance, inferInstance, inferInstance, inferInstance, embed K,
      fun n k A => embed_spread (n := n) (k := k) rfl A, fun _ A B => embed_dist A B,
      embed_dense, completion_unit_iso, small_ranks K, all_ranks K⟩
