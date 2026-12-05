import OMAStatements.S_mo_376320
import Mathlib

open Finset
open OMA.S_mo_376320

namespace OMA.P_mo_376320

noncomputable def up (P : DifferentialGraph) (n : ℕ)
    (v : Fin (P.width n) → ℝ) (x : Fin (P.width (n+1))) : ℝ :=
  ∑ y, if P.edge n y x then v y else 0

noncomputable def down (P : DifferentialGraph) (n : ℕ)
    (v : Fin (P.width (n+1)) → ℝ) (x : Fin (P.width n)) : ℝ :=
  ∑ y, if P.edge n x y then v y else 0

def inner {n : ℕ} (v w : Fin n → ℝ) : ℝ := ∑ x, v x * w x

theorem up_down_adjoint (P : DifferentialGraph) (n : ℕ)
    (v : Fin (P.width n) → ℝ) (w : Fin (P.width (n+1)) → ℝ) :
    inner (up P n v) w = inner v (down P n w) := by
  classical
  simp only [inner, up, down, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> ring

theorem common_up (P : DifferentialGraph) (n : ℕ) (x y : Fin (P.width n)) :
    (∑ z : Fin (P.width (n+1)),
      (if P.edge n x z then (1 : ℝ) else 0) * (if P.edge n y z then 1 else 0)) =
      (((univ : Finset (Fin (P.width (n+1)))).filter
         (fun z => P.edge n x z ∧ P.edge n y z)).card : ℝ) := by
  classical
  simp only [Nat.cast_card, ← sum_boole]
  apply sum_congr rfl
  intro z _
  split_ifs <;> simp_all

theorem common_down (P : DifferentialGraph) (n : ℕ) (x y : Fin (P.width (n+1))) :
    (∑ z : Fin (P.width n),
      (if P.edge n z x then (1 : ℝ) else 0) * (if P.edge n z y then 1 else 0)) =
      (((univ : Finset (Fin (P.width n))).filter
         (fun z => P.edge n z x ∧ P.edge n z y)).card : ℝ) := by
  classical
  simp only [← sum_boole]
  apply sum_congr rfl
  intro z _
  split_ifs <;> simp_all

theorem coeff_relation (P : DifferentialGraph) (n : ℕ) (x y : Fin (P.width (n+1))) :
    (∑ z : Fin (P.width (n+2)),
      (if P.edge (n+1) x z then (1 : ℝ) else 0) * (if P.edge (n+1) y z then 1 else 0)) =
    (∑ z : Fin (P.width n),
      (if P.edge n z x then (1 : ℝ) else 0) * (if P.edge n z y then 1 else 0)) +
      (if x = y then 1 else 0) := by
  classical
  rw [common_up, common_down]
  have h := P.differential (n+1) x y
  dsimp only at h
  have hc := congrArg (fun z : ℕ => (z : ℝ)) h
  simpa only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hc

theorem edge_factor (b : Bool) (x : ℝ) :
    (if b then x else 0) = (if b then 1 else 0) * x := by cases b <;> simp

theorem up_eq (P : DifferentialGraph) (n : ℕ)
    (v : Fin (P.width n) → ℝ) (x : Fin (P.width (n+1))) :
    up P n v x = ∑ y, (if P.edge n y x then (1 : ℝ) else 0) * v y := by
  unfold up
  apply sum_congr rfl
  intro y _
  exact edge_factor _ _

theorem down_eq (P : DifferentialGraph) (n : ℕ)
    (v : Fin (P.width (n+1)) → ℝ) (x : Fin (P.width n)) :
    down P n v x = ∑ y, (if P.edge n x y then (1 : ℝ) else 0) * v y := by
  unfold down
  apply sum_congr rfl
  intro y _
  exact edge_factor _ _

theorem commutation (P : DifferentialGraph) (n : ℕ) (v : Fin (P.width (n+1)) → ℝ)
    (x : Fin (P.width (n+1))) :
    down P (n+1) (up P (n+1) v) x = up P n (down P n v) x + v x := by
  classical
  simp only [down_eq, up_eq, mul_sum]
  simp_rw [← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, coeff_relation, add_mul]
  simp only [sum_add_distrib]
  congr 1
  · rw [sum_comm]
    simp only [sum_mul]
  · simp

theorem up_add (P : DifferentialGraph) (k : ℕ)
    (v w : Fin (P.width k) → ℝ) :
    up P k (fun x => v x + w x) = fun x => up P k v x + up P k w x := by
  funext x
  simp only [up_eq, mul_add, sum_add_distrib]

theorem up_smul (P : DifferentialGraph) (k : ℕ) (c : ℝ)
    (v : Fin (P.width k) → ℝ) :
    up P k (fun x => c * v x) = fun x => c * up P k v x := by
  funext x
  simp only [up_eq, mul_sum]
  apply sum_congr rfl
  intro y _
  ring

abbrev Vertex (P : DifferentialGraph) := Σ n, Fin (P.width n)

noncomputable def U (P : DifferentialGraph) (v : Vertex P → ℝ) : Vertex P → ℝ
  | ⟨0, _⟩ => 0
  | ⟨n+1, x⟩ => up P n (fun y => v ⟨n, y⟩) x

noncomputable def D (P : DifferentialGraph) (v : Vertex P → ℝ) : Vertex P → ℝ
  | ⟨n, x⟩ => down P n (fun y => v ⟨n+1, y⟩) x

theorem U_add (P : DifferentialGraph) (v w : Vertex P → ℝ) :
    U P (v+w) = U P v + U P w := by
  funext ⟨n, x⟩
  cases n with
  | zero => simp [U]
  | succ n =>
    change up P n (fun y => v ⟨n,y⟩ + w ⟨n,y⟩) x = _
    exact congrFun (up_add P n _ _) x

theorem U_smul (P : DifferentialGraph) (c : ℝ) (v : Vertex P → ℝ) :
    U P (c • v) = c • U P v := by
  funext ⟨n, x⟩
  cases n with
  | zero => simp [U]
  | succ n =>
    change up P n (fun y => c * v ⟨n,y⟩) x = _
    exact congrFun (up_smul P n c _) x

theorem down_add (P : DifferentialGraph) (k : ℕ)
    (v w : Fin (P.width (k+1)) → ℝ) :
    down P k (fun x => v x + w x) = fun x => down P k v x + down P k w x := by
  funext x
  simp only [down_eq, mul_add, sum_add_distrib]

theorem down_smul (P : DifferentialGraph) (k : ℕ) (c : ℝ)
    (v : Fin (P.width (k+1)) → ℝ) :
    down P k (fun x => c * v x) = fun x => c * down P k v x := by
  funext x
  simp only [down_eq, mul_sum]
  apply sum_congr rfl
  intro y _
  ring

noncomputable def upOp (P : DifferentialGraph) : Module.End ℝ (Vertex P → ℝ) where
  toFun := U P
  map_add' := U_add P
  map_smul' := U_smul P

noncomputable def downOp (P : DifferentialGraph) : Module.End ℝ (Vertex P → ℝ) where
  toFun := D P
  map_add' := by
    intro v w
    funext ⟨n,x⟩
    change down P n (fun y => v ⟨n+1,y⟩ + w ⟨n+1,y⟩) x = _
    exact congrFun (down_add P n _ _) x
  map_smul' := by
    intro c v
    funext ⟨n,x⟩
    change down P n (fun y => c * v ⟨n+1,y⟩) x = _
    exact congrFun (down_smul P n c _) x

theorem coeff_bottom (P : DifferentialGraph) (x y : Fin (P.width 0)) :
    (∑ z : Fin (P.width 1),
      (if P.edge 0 x z then (1 : ℝ) else 0) * (if P.edge 0 y z then 1 else 0)) =
      (if x = y then 1 else 0) := by
  classical
  rw [common_up]
  have h := P.differential 0 x y
  dsimp only at h
  have hc := congrArg (fun z : ℕ => (z : ℝ)) h
  simpa only [zero_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hc

theorem bottom_commutation (P : DifferentialGraph) (v : Fin (P.width 0) → ℝ)
    (x : Fin (P.width 0)) : down P 0 (up P 0 v) x = v x := by
  classical
  simp only [down_eq, up_eq, mul_sum]
  simp_rw [← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul]
  calc
    _ = ∑ y : Fin (P.width 0), (if x = y then (1 : ℝ) else 0) * v y := by
      apply sum_congr rfl
      intro y _
      congr 1
      exact coeff_bottom P x y
    _ = v x := by simp

theorem commutator (P : DifferentialGraph) : downOp P * upOp P = upOp P * downOp P + 1 := by
  ext v ⟨n,x⟩
  cases n with
  | zero =>
    change down P 0 (up P 0 (fun y => v ⟨0,y⟩)) x = _
    simpa [upOp, downOp, U, D] using bottom_commutation P (fun y => v ⟨0,y⟩) x
  | succ n =>
    change down P (n+1) (up P (n+1) (fun y => v ⟨n+1,y⟩)) x =
      up P n (down P n (fun y => v ⟨n+1,y⟩)) x + v ⟨n+1,x⟩
    exact commutation P n _ x

lemma commute_power {R : Type*} [Ring R] (d u : R) (h : d*u = u*d + 1) :
    ∀ n : ℕ, d * u^(n+1) = u^(n+1)*d + (n+1 : ℕ) * u^n := by
  intro n
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih]
    rw [add_mul, mul_assoc, h]
    simp only [mul_add, mul_one, Nat.cast_add, Nat.cast_one]
    noncomm_ring

lemma commute_power_all {R : Type*} [Ring R] (d u : R) (h : d*u = u*d + 1)
    (n : ℕ) : d * u^n = u^n*d + (n : R) * u^(n-1) := by
  cases n with
  | zero => simp
  | succ n => simpa using commute_power d u h n

open Finset

lemma normal_order {R : Type*} [Ring R] (d u : R) (h : d*u = u*d + 1) :
    ∀ n m : ℕ, n ≤ m →
      d^n * u^m = ∑ i ∈ range (n+1),
        ((n.choose i * m.descFactorial i : ℕ) : R) * u^(m-i) * d^(n-i) := by
  intro n
  induction n with
  | zero =>
    intro m hm
    simp
  | succ n ih =>
    intro m hm
    have hnm : n ≤ m := by omega
    have hnm' : n ≤ m-1 := by omega
    rw [pow_succ, mul_assoc, commute_power_all d u h]
    rw [mul_add, ← mul_assoc, ih m hnm]
    have hmove : d^n * ((m : R) * u^(m-1)) = (m : R) * (d^n * u^(m-1)) := by
      rw [← mul_assoc, (Nat.cast_commute m (d^n)).symm.eq, mul_assoc]
    rw [hmove, ih (m-1) hnm']
    simp only [sum_mul, mul_sum]
    let F : ℕ → R := fun i =>
      ((n.choose i * m.descFactorial i : ℕ) : R) * u^(m-i) * d^(n-i) * d
    let G : ℕ → R := fun i =>
      (m : R) * (((n.choose i * (m-1).descFactorial i : ℕ) : R) * u^(m-1-i) * d^(n-i))
    let H : ℕ → R := fun i =>
      (((n+1).choose i * m.descFactorial i : ℕ) : R) * u^(m-i) * d^(n+1-i)
    change (∑ i ∈ range (n+1), F i) + (∑ i ∈ range (n+1), G i) =
      ∑ i ∈ range (n+2), H i
    have hF : F (n+1) = 0 := by simp [F, Nat.choose_eq_zero_of_lt]
    have h0 : H 0 = F 0 := by simp [H, F, pow_succ, mul_assoc]
    have hs : ∀ i ≤ n, H (i+1) = F (i+1) + G i := by
      intro i hi
      have hfac : m * (m-1).descFactorial i = m.descFactorial (i+1) := by
        have hm1 : 1 ≤ m := by omega
        conv_rhs => rw [← Nat.sub_add_cancel hm1, Nat.succ_descFactorial_succ]
        rw [Nat.sub_add_cancel hm1]
      have he1 : n+1-(i+1) = n-i := by omega
      have he2 : m-1-i = m-(i+1) := by omega
      by_cases heq : i = n
      · subst i
        simp only [H, F, G, Nat.choose_succ_succ', Nat.choose_self,
          Nat.choose_eq_zero_of_lt (by omega : n < n+1), zero_add,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
          zero_mul, add_zero, he1, he2, Nat.sub_self, pow_zero, mul_one]
        push_cast at *
        rw [← hfac]
        push_cast
        noncomm_ring
      · have hi' : i < n := by omega
        have he3 : n-(i+1)+1 = n-i := by omega
        simp only [H, F, G, Nat.choose_succ_succ', Nat.cast_mul, Nat.cast_add,
          he1, he2, ← pow_succ, he3]
        rw [← hfac]
        push_cast
        simp only [mul_assoc, ← pow_succ, he3]
        have hc : ((n.choose i : ℕ) : R) * (m : R) = (m : R) * ((n.choose i : ℕ) : R) :=
          (Nat.cast_commute _ _).eq
        noncomm_ring
        simp only [← mul_assoc, hc]
        noncomm_ring
    symm
    calc
      _ = (∑ i ∈ range (n+1), H (i+1)) + H 0 := sum_range_succ' H (n+1)
      _ = (∑ i ∈ range (n+1), (F (i+1) + G i)) + F 0 := by
        rw [h0]
        congr 1
        apply sum_congr rfl
        intro i hi
        exact hs i (Nat.le_of_lt_succ (mem_range.mp hi))
      _ = (∑ i ∈ range (n+2), F i) + ∑ i ∈ range (n+1), G i := by
        calc
          _ = ((∑ i ∈ range (n+1), F (i+1)) + F 0) +
              ∑ i ∈ range (n+1), G i := by rw [sum_add_distrib]; ac_rfl
          _ = _ := congrArg (fun a : R => a + ∑ i ∈ range (n+1), G i)
            (sum_range_succ' F (n+1)).symm
      _ = _ := by rw [sum_range_succ, hF, add_zero]



lemma normal_order_square {R : Type*} [Ring R] (d u : R) (h : d*u = u*d + 1)
    (m : ℕ) : d^m * u^m =
      ∑ i ∈ range (m+1), ((m.choose i * m.choose i * (m-i).factorial : ℕ) : R) * u^i * d^i := by
  rw [normal_order d u h m m (le_refl m)]
  rw [← sum_range_reflect _ (m+1)]
  apply sum_congr rfl
  intro i hi
  have him : i ≤ m := by simpa using mem_range.mp hi
  have hm : m - (m-i) = i := Nat.sub_sub_self him
  simp only [Nat.add_sub_cancel, hm, Nat.choose_symm him, Nat.descFactorial_eq_factorial_mul_choose]
  congr 2
  congr 1
  ring

theorem down_pow_support (P : DifferentialGraph) (v : Vertex P → ℝ) (k : ℕ)
    (hv : ∀ n (x : Fin (P.width n)), k < n → v ⟨n,x⟩ = 0) :
    ∀ i n (x : Fin (P.width n)), k < n+i → (downOp P ^ i) v ⟨n,x⟩ = 0 := by
  intro i
  induction i with
  | zero =>
    intro n x hn
    simpa using hv n x (by omega)
  | succ i ih =>
    intro n x hn
    simp only [pow_succ', Module.End.mul_apply]
    change down P n (fun y => (downOp P ^ i) v ⟨n+1,y⟩) x = 0
    simp only [down_eq]
    apply sum_eq_zero
    intro y _
    have hz := ih (n+1) y (by omega)
    simp [hz]

noncomputable def basis (P : DifferentialGraph) (k : ℕ) (x : Fin (P.width k)) : Vertex P → ℝ :=
  Pi.single ⟨k,x⟩ 1

theorem basis_support (P : DifferentialGraph) (k : ℕ) (x : Fin (P.width k)) :
    ∀ n (y : Fin (P.width n)), k < n → basis P k x ⟨n,y⟩ = 0 := by
  intro n y hn
  classical
  unfold basis
  apply Pi.single_eq_of_ne
  intro h
  have h' := congrArg Sigma.fst h
  change n = k at h'
  omega

theorem basis_down_vanish (P : DifferentialGraph) (k : ℕ) (x : Fin (P.width k))
    (i : ℕ) (hi : k < i) : (downOp P ^ i) (basis P k x) = 0 := by
  funext ⟨n,y⟩
  change (downOp P ^ i) (basis P k x) ⟨n,y⟩ = 0
  exact down_pow_support P _ k (basis_support P k x) i n y (by omega)

def layer (P : DifferentialGraph) (k : ℕ) (v : Vertex P → ℝ) : Fin (P.width k) → ℝ :=
  fun x => v ⟨k,x⟩

theorem global_adjoint (P : DifferentialGraph) (n : ℕ) (v w : Vertex P → ℝ) :
    inner (layer P (n+1) (upOp P v)) (layer P (n+1) w) =
      inner (layer P n v) (layer P n (downOp P w)) := by
  exact up_down_adjoint P n (layer P n v) (layer P (n+1) w)

theorem global_pow_adjoint (P : DifferentialGraph) (k m : ℕ) (v w : Vertex P → ℝ) :
    inner (layer P (k+m) ((upOp P ^ m) v)) (layer P (k+m) w) =
      inner (layer P k v) (layer P k ((downOp P ^ m) w)) := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ' (upOp P), Module.End.mul_apply]
    rw [← Nat.add_assoc k m 1]
    rw [global_adjoint]
    rw [ih]
    rw [pow_succ (downOp P), Module.End.mul_apply]

theorem basis_inner (P : DifferentialGraph) (k : ℕ) (x : Fin (P.width k)) (v : Vertex P → ℝ) :
    inner (layer P k (basis P k x)) (layer P k v) = v ⟨k,x⟩ := by
  classical
  simp [inner, layer, basis, Pi.single_apply]

theorem norm_identity (P : DifferentialGraph) (k m : ℕ) (x : Fin (P.width k)) :
    inner (layer P (k+m) ((upOp P ^ m) (basis P k x)))
          (layer P (k+m) ((upOp P ^ m) (basis P k x))) =
    ((downOp P ^ m * upOp P ^ m) (basis P k x)) ⟨k,x⟩ := by
  rw [global_pow_adjoint]
  simp only [basis_inner, Module.End.mul_apply]

theorem norm_formula (P : DifferentialGraph) (k m : ℕ) (x : Fin (P.width k)) (hkm : k ≤ m) :
    inner (layer P (k+m) ((upOp P ^ m) (basis P k x)))
          (layer P (k+m) ((upOp P ^ m) (basis P k x))) =
    ∑ i ∈ range (k+1), ((m.choose i * m.choose i * (m-i).factorial : ℕ) : ℝ) *
      ((upOp P ^ i * downOp P ^ i) (basis P k x)) ⟨k,x⟩ := by
  rw [norm_identity, normal_order_square _ _ (commutator P) m]
  simp only [LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply,
    Module.End.natCast_apply, Pi.smul_apply, nsmul_eq_mul]
  symm
  apply sum_subset (range_mono (by omega))
  intro i him hik
  have hi : k < i := by
    have hh : k+1 ≤ i := not_lt.mp (fun h => hik (mem_range.mpr h))
    omega
  simp [basis_down_vanish P k x i hi]

def rootVertex (P : DifferentialGraph) : Fin (P.width 0) :=
  ⟨0, by rw [P.root]; exact Nat.zero_lt_one⟩

theorem root_unique (P : DifferentialGraph) (x : Fin (P.width 0)) : x = rootVertex P := by
  apply Fin.ext
  have h : x.val < 1 := by simpa only [P.root] using x.isLt
  change x.val = 0
  omega

theorem dimension_eq_up (P : DifferentialGraph) :
    ∀ n (x : Fin (P.width n)),
      ((upOp P ^ n) (basis P 0 (rootVertex P))) ⟨n,x⟩ = (dimension P n x : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro x
    have hx := root_unique P x
    subst x
    simp [basis, dimension]
  | succ n ih =>
    intro x
    rw [pow_succ', Module.End.mul_apply]
    change up P n (fun y => (upOp P ^ n) (basis P 0 (rootVertex P)) ⟨n,y⟩) x = _
    simp only [up, dimension, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
    apply sum_congr rfl
    intro y _
    split_ifs <;> simp [ih]

theorem root_down (P : DifferentialGraph) (k : ℕ) (x : Fin (P.width k)) :
    ((downOp P ^ k) (basis P k x)) ⟨0, rootVertex P⟩ = (dimension P k x : ℝ) := by
  have h := global_pow_adjoint P 0 k (basis P 0 (rootVertex P)) (basis P k x)
  rw [Nat.zero_add k] at h
  have hs : ∀ {n : ℕ} (v w : Fin n → ℝ), inner v w = inner w v := by
    intro n v w
    simp [inner, mul_comm]
  rw [hs, basis_inner, basis_inner, dimension_eq_up] at h
  exact h.symm

theorem top_coeff (P : DifferentialGraph) (k : ℕ) (x : Fin (P.width k)) :
    ((upOp P ^ k * downOp P ^ k) (basis P k x)) ⟨k,x⟩ = (dimension P k x : ℝ)^2 := by
  have h := global_pow_adjoint P 0 k ((downOp P ^ k) (basis P k x)) (basis P k x)
  rw [Nat.zero_add k] at h
  have hs : ∀ {n : ℕ} (v w : Fin n → ℝ), inner v w = inner w v := by
    intro n v w
    simp [inner, mul_comm]
  rw [hs, basis_inner] at h
  simp only [Module.End.mul_apply]
  rw [h]
  simp only [inner, layer]
  have hs : ∀ y : Fin (P.width 0), y = rootVertex P := root_unique P
  simp only [hs, root_down]
  simp [P.root, pow_two]

theorem coeff_nonneg (P : DifferentialGraph) (k : ℕ) (x : Fin (P.width k))
    (i : ℕ) (hi : i ≤ k) :
    0 ≤ ((upOp P ^ i * downOp P ^ i) (basis P k x)) ⟨k,x⟩ := by
  have h := global_pow_adjoint P (k-i) i ((downOp P ^ i) (basis P k x)) (basis P k x)
  rw [Nat.sub_add_cancel hi] at h
  have hs : ∀ {n : ℕ} (v w : Fin n → ℝ), inner v w = inner w v := by
    intro n v w
    simp [inner, mul_comm]
  rw [hs, basis_inner] at h
  simp only [Module.End.mul_apply]
  rw [h]
  unfold inner
  exact sum_nonneg (fun y hy => mul_self_nonneg _)

lemma coeff_eq (m k i : ℕ) (him : i ≤ m) :
    ((m.choose i * m.choose i * (m-i).factorial : ℕ) : ℝ) / (m+k).factorial =
      (m.descFactorial i : ℝ) / ((i.factorial : ℝ)^2 * (m+1).ascFactorial k) := by
  have hc : (m.choose i : ℝ) * (i.factorial : ℝ) * ((m-i).factorial : ℝ) = m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial him
  have hd : (m.descFactorial i : ℝ) = (i.factorial : ℝ) * (m.choose i : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m i
  have ha : (m.factorial : ℝ) * ((m+1).ascFactorial k : ℝ) = (m+k).factorial := by
    exact_mod_cast Nat.factorial_mul_ascFactorial m k
  have h1 : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have h2 : ((m+k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m+k)
  have h3 : ((m+1).ascFactorial k : ℝ) ≠ 0 := by
    have hp : 0 < (m+1).ascFactorial k :=
      lt_of_lt_of_le (Nat.pow_pos (by omega)) (Nat.pow_succ_le_ascFactorial (m+1) k)
    exact_mod_cast hp.ne'
  push_cast
  field_simp
  calc
    (m.choose i : ℝ)^2 * ((m-i).factorial : ℝ) *
      (i.factorial : ℝ)^2 * ((m+1).ascFactorial k : ℝ) =
      ((m.choose i : ℝ) * (i.factorial : ℝ) * ((m-i).factorial : ℝ)) *
      (((i.factorial : ℝ) * (m.choose i : ℝ)) * ((m+1).ascFactorial k : ℝ)) := by ring
    _ = (m+k).factorial * (m.descFactorial i : ℝ) := by rw [hc, ← hd, ← ha]; ring

lemma desc_bound (m k i : ℕ) (hi : i ≤ k) :
    m.descFactorial i * (m+1)^(k-i) ≤ (m+1).ascFactorial k := by
  calc
    _ ≤ (m+1)^i * (m+1)^(k-i) := by
      apply Nat.mul_le_mul_right
      exact (Nat.descFactorial_le_pow m i).trans (Nat.pow_le_pow_left (by omega) i)
    _ = (m+1)^k := by rw [← pow_add, Nat.add_sub_of_le hi]
    _ ≤ _ := Nat.pow_succ_le_ascFactorial (m+1) k

lemma coeff_bound (m k i : ℕ) (hik : i ≤ k) (him : i ≤ m) :
    ((m.choose i * m.choose i * (m-i).factorial : ℕ) : ℝ) / (m+k).factorial ≤
      1 / ((i.factorial : ℝ)^2 * ((m+1 : ℕ) : ℝ)^(k-i)) := by
  rw [coeff_eq m k i him]
  have hd : (0 : ℝ) ≤ m.descFactorial i := by positivity
  have hf : (0 : ℝ) < (i.factorial : ℝ)^2 := by positivity
  have hp : (0 : ℝ) < ((m+1 : ℕ) : ℝ)^(k-i) := by positivity
  have ha : (0 : ℝ) < ((m+1).ascFactorial k : ℝ) := by
    have h : 0 < (m+1).ascFactorial k :=
      lt_of_lt_of_le (Nat.pow_pos (by omega)) (Nat.pow_succ_le_ascFactorial (m+1) k)
    exact_mod_cast h
  have hb : (m.descFactorial i : ℝ) * ((m+1 : ℕ) : ℝ)^(k-i) ≤
      ((m+1).ascFactorial k : ℝ) := by exact_mod_cast desc_bound m k i hik
  apply (div_le_div_iff₀ (mul_pos hf ha) (mul_pos hf hp)).2
  nlinarith [mul_le_mul_of_nonneg_left hb (le_of_lt hf)]

lemma coeff_lower_bound (m k i : ℕ) (hik : i < k) (him : i ≤ m) :
    ((m.choose i * m.choose i * (m-i).factorial : ℕ) : ℝ) / (m+k).factorial ≤
      1 / ((m+1 : ℕ) : ℝ) := by
  apply (coeff_bound m k i (by omega) him).trans
  have hf : (1 : ℝ) ≤ (i.factorial : ℝ)^2 := by
    exact one_le_pow₀ (by exact_mod_cast Nat.factorial_pos i)
  have hp : (((m+1 : ℕ) : ℝ)) ≤ ((m+1 : ℕ) : ℝ)^(k-i) := by
    apply le_self_pow₀ (by exact_mod_cast (show 1 ≤ m+1 by omega))
    omega
  have hpos : (0 : ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  have hd : (((m+1 : ℕ) : ℝ)) ≤ (i.factorial : ℝ)^2 * ((m+1 : ℕ) : ℝ)^(k-i) := by
    nlinarith
  exact one_div_le_one_div_of_le hpos hd

lemma coeff_top_bound (m k : ℕ) (hkm : k ≤ m) :
    ((m.choose k * m.choose k * (m-k).factorial : ℕ) : ℝ) / (m+k).factorial ≤
      1 / (k.factorial : ℝ)^2 := by
  simpa using coeff_bound m k k (le_refl k) hkm


noncomputable def coefficient (P : DifferentialGraph) (k : ℕ) (x : Fin (P.width k)) (i : ℕ) : ℝ :=
    ((upOp P ^ i * downOp P ^ i) (basis P k x)) ⟨k,x⟩

noncomputable def normAt (P : DifferentialGraph) (k m : ℕ) (x : Fin (P.width k)) : ℝ :=
    inner (layer P (k+m) ((upOp P ^ m) (basis P k x)))
          (layer P (k+m) ((upOp P ^ m) (basis P k x)))

lemma norm_bound (P : DifferentialGraph) (k m : ℕ) (x : Fin (P.width k)) (hkm : k ≤ m) :
    normAt P k m x / (m+k).factorial ≤
      (dimension P k x : ℝ)^2 / (k.factorial : ℝ)^2 +
        (∑ i ∈ range k, coefficient P k x i) / ((m+1 : ℕ) : ℝ) := by
  have h := norm_formula P k m x hkm
  change normAt P k m x = ∑ i ∈ range (k+1),
    ((m.choose i * m.choose i * (m-i).factorial : ℕ) : ℝ) * coefficient P k x i at h
  rw [h, sum_range_succ, add_div, sum_div]
  have htop : coefficient P k x k = (dimension P k x : ℝ)^2 := top_coeff P k x
  rw [htop]
  have hpos : (0 : ℝ) ≤ (dimension P k x : ℝ)^2 := sq_nonneg _
  have ht := mul_le_mul_of_nonneg_right (coeff_top_bound m k hkm) hpos
  have hl : (∑ i ∈ range k,
      (((m.choose i * m.choose i * (m-i).factorial : ℕ) : ℝ) * coefficient P k x i) /
        (m+k).factorial) ≤ (∑ i ∈ range k, coefficient P k x i) / ((m+1 : ℕ) : ℝ) := by
    rw [sum_div]
    apply sum_le_sum
    intro i hi
    have hik : i < k := mem_range.mp hi
    have hn := coeff_nonneg P k x i (by omega)
    change 0 ≤ coefficient P k x i at hn
    have hb := mul_le_mul_of_nonneg_right (coeff_lower_bound m k i hik (by omega)) hn
    convert hb using 1 <;> ring
  have ht' : (((m.choose k * m.choose k * (m-k).factorial : ℕ) : ℝ) *
      (dimension P k x : ℝ)^2) / (m+k).factorial ≤
      (dimension P k x : ℝ)^2 / (k.factorial : ℝ)^2 := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm, mul_left_comm, mul_assoc] using ht
  linarith

theorem down_up_root (P : DifferentialGraph) (m k : ℕ) :
    ((downOp P ^ m * upOp P ^ (m+k)) (basis P 0 (rootVertex P))) =
      (((m+k).descFactorial m : ℕ) : ℝ) • ((upOp P ^ k) (basis P 0 (rootVertex P))) := by
  rw [normal_order _ _ (commutator P) m (m+k) (by omega)]
  ext ⟨n,x⟩
  simp only [LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply,
    Module.End.natCast_apply, Pi.smul_apply, nsmul_eq_mul]
  rw [sum_eq_single m]
  · simp
  · intro i hi him
    have hi' : i < m := by have := mem_range.mp hi; omega
    have hv := basis_down_vanish P 0 (rootVertex P) (m-i) (by omega)
    simp [hv]
  · intro hm
    exact (hm (mem_range.mpr (by omega))).elim

theorem root_norm (P : DifferentialGraph) (n : ℕ) :
    inner (layer P n ((upOp P ^ n) (basis P 0 (rootVertex P))))
      (layer P n ((upOp P ^ n) (basis P 0 (rootVertex P)))) = n.factorial := by
  have h := norm_formula P 0 n (rootVertex P) (by omega)
  rw [Nat.zero_add n, sum_range_one] at h
  simpa [basis] using h

theorem cross_term (P : DifferentialGraph) (k m : ℕ) (x : Fin (P.width k)) :
    inner (layer P (k+m) ((upOp P ^ m) (basis P k x)))
      (layer P (k+m) ((upOp P ^ (m+k)) (basis P 0 (rootVertex P)))) =
      (((m+k).descFactorial m : ℕ) : ℝ) * (dimension P k x : ℝ) := by
  have h := global_pow_adjoint P k m (basis P k x)
    ((upOp P ^ (m+k)) (basis P 0 (rootVertex P)))
  rw [basis_inner, ← Module.End.mul_apply, down_up_root] at h
  simpa only [Pi.smul_apply, smul_eq_mul, dimension_eq_up] using h

def globalFunction (P : DifferentialGraph) (f : (n : ℕ) → Fin (P.width n) → ℝ) : Vertex P → ℝ :=
  fun z => f z.1 z.2

theorem harmonic_fixed (P : DifferentialGraph) (f : (n : ℕ) → Fin (P.width n) → ℝ)
    (hf : Harmonic P f) : downOp P (globalFunction P f) = globalFunction P f := by
  funext ⟨n,x⟩
  exact (hf n x).symm

theorem harmonic_pow_fixed (P : DifferentialGraph) (f : (n : ℕ) → Fin (P.width n) → ℝ)
    (hf : Harmonic P f) (m : ℕ) : (downOp P ^ m) (globalFunction P f) = globalFunction P f := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, harmonic_fixed P f hf]

theorem harmonic_at (P : DifferentialGraph) (f : (n : ℕ) → Fin (P.width n) → ℝ)
    (hf : Harmonic P f) (k m : ℕ) (x : Fin (P.width k)) :
    inner (layer P (k+m) ((upOp P ^ m) (basis P k x)))
      (layer P (k+m) (globalFunction P f)) = f k x := by
  rw [global_pow_adjoint, harmonic_pow_fixed P f hf, basis_inner]
  rfl

theorem harmonic_normalization (P : DifferentialGraph) (f : (n : ℕ) → Fin (P.width n) → ℝ)
    (hf : Harmonic P f) (h0 : normalized P f) (n : ℕ) :
    inner (layer P n ((upOp P ^ n) (basis P 0 (rootVertex P))))
      (layer P n (globalFunction P f)) = 1 := by
  have h := harmonic_at P f hf 0 n (rootVertex P)
  rw [Nat.zero_add n] at h
  rw [h, h0]

lemma inner_sub_self {n : ℕ} (v w : Fin n → ℝ) (c : ℝ) :
    inner (fun y => v y - c * w y) (fun y => v y - c * w y) =
      inner v v - 2*c*inner v w + c^2*inner w w := by
  unfold inner
  calc
    _ = ∑ y, (v y * v y - (2*c)*(v y*w y) + c^2*(w y*w y)) := by
      apply sum_congr rfl
      intro y _
      ring
    _ = _ := by simp [sum_sub_distrib, sum_add_distrib, mul_sum]

noncomputable def residual (P : DifferentialGraph) (k m : ℕ) (x : Fin (P.width k)) :
    Fin (P.width (k+m)) → ℝ := fun y =>
  ((upOp P ^ m) (basis P k x)) ⟨k+m,y⟩ - plancherel P k x *
    ((upOp P ^ (m+k)) (basis P 0 (rootVertex P))) ⟨k+m,y⟩

lemma residual_bound (P : DifferentialGraph) (k m : ℕ) (x : Fin (P.width k)) (hkm : k ≤ m) :
    inner (residual P k m x) (residual P k m x) / (m+k).factorial ≤
      (∑ i ∈ range k, coefficient P k x i) / ((m+1 : ℕ) : ℝ) := by
  have h := norm_bound P k m x hkm
  have hc := cross_term P k m x
  have hr := root_norm P (k+m)
  have hs : (k.factorial : ℝ) * ((m+k).descFactorial m : ℝ) = (m+k).factorial := by
    have ht := Nat.factorial_mul_descFactorial (n := m+k) (k := m) (by omega)
    simp only [Nat.add_sub_cancel_left] at ht
    exact_mod_cast ht
  have hfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hnfac : ((m+k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m+k)
  have hr' : inner (layer P (k+m) ((upOp P ^ (m+k)) (basis P 0 (rootVertex P))))
      (layer P (k+m) ((upOp P ^ (m+k)) (basis P 0 (rootVertex P)))) = (m+k).factorial := by
    rw [Nat.add_comm k m]
    exact root_norm P (m+k)
  unfold residual
  change inner (fun y => layer P (k+m) ((upOp P ^ m) (basis P k x)) y -
    plancherel P k x * layer P (k+m) ((upOp P ^ (m+k)) (basis P 0 (rootVertex P))) y)
    (fun y => layer P (k+m) ((upOp P ^ m) (basis P k x)) y -
    plancherel P k x * layer P (k+m) ((upOp P ^ (m+k)) (basis P 0 (rootVertex P))) y) / _ ≤ _
  rw [inner_sub_self, hc, hr']
  simp only [← mul_assoc]
  change (normAt P k m x - 2 * plancherel P k x *
    (((m+k).descFactorial m : ℕ) : ℝ) * (dimension P k x : ℝ) +
    plancherel P k x ^ 2 * (m+k).factorial) / (m+k).factorial ≤ _
  unfold plancherel
  have hid : (((m+k).descFactorial m : ℕ) : ℝ) = (m+k).factorial / (k.factorial : ℝ) := by
    apply eq_div_iff hfac |>.2
    nlinarith [hs]
  rw [hid]
  have heq : (normAt P k m x - 2 * ((dimension P k x : ℝ) / k.factorial) *
    ((m+k).factorial / (k.factorial : ℝ)) * (dimension P k x : ℝ) +
    ((dimension P k x : ℝ) / k.factorial)^2 * (m+k).factorial) / (m+k).factorial =
    normAt P k m x / (m+k).factorial - (dimension P k x : ℝ)^2 / (k.factorial : ℝ)^2 := by
      field_simp
      ring
  rw [heq]
  linarith

theorem dim_sq_sum (P : DifferentialGraph) (n : ℕ) :
    (∑ x : Fin (P.width n), (dimension P n x : ℝ)^2) = n.factorial := by
  have h := root_norm P n
  simp only [inner, layer, dimension_eq_up, ← pow_two] at h
  exact h

theorem harmonic_sq_bound (P : DifferentialGraph) (f : (n : ℕ) → Fin (P.width n) → ℝ)
    (hn : nonnegative P f) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ n x, f n x ≤ C * plancherel P n x) (n : ℕ) :
    (∑ x : Fin (P.width n), (f n x)^2) ≤ C^2 / n.factorial := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hfac : (n.factorial : ℝ) ≠ 0 := ne_of_gt hf
  have hs : (∑ x : Fin (P.width n), (dimension P n x : ℝ)^2) = n.factorial := dim_sq_sum P n
  calc
    _ ≤ ∑ x : Fin (P.width n), (C / (n.factorial : ℝ))^2 * (dimension P n x : ℝ)^2 := by
      apply sum_le_sum
      intro x _
      have hp : 0 ≤ (C / (n.factorial : ℝ)) * (dimension P n x : ℝ) := by positivity
      have hx : f n x ≤ (C / (n.factorial : ℝ)) * (dimension P n x : ℝ) := by
        have h := hb n x
        unfold plancherel at h
        convert h using 1 <;> ring
      have hsq := sq_le_sq₀ (hn n x) hp |>.2 hx
      nlinarith [hsq]
    _ = (C / (n.factorial : ℝ))^2 * n.factorial := by rw [← mul_sum, hs]
    _ = C^2 / n.factorial := by field_simp

lemma inner_sub_left {n : ℕ} (v w z : Fin n → ℝ) (c : ℝ) :
    inner (fun y => v y - c*w y) z = inner v z - c * inner w z := by
  unfold inner
  calc
    _ = ∑ y, (v y*z y - c*(w y*z y)) := by
      apply sum_congr rfl
      intro y _
      ring
    _ = _ := by simp [sum_sub_distrib, mul_sum]

theorem residual_pairing (P : DifferentialGraph) (f : (n : ℕ) → Fin (P.width n) → ℝ)
    (hf : Harmonic P f) (h0 : normalized P f) (k m : ℕ) (x : Fin (P.width k)) :
    inner (residual P k m x) (layer P (k+m) (globalFunction P f)) =
      f k x - plancherel P k x := by
  unfold residual
  change inner (fun y => layer P (k+m) ((upOp P ^ m) (basis P k x)) y -
    plancherel P k x * layer P (k+m) ((upOp P ^ (m+k)) (basis P 0 (rootVertex P))) y) _ = _
  rw [inner_sub_left, harmonic_at P f hf]
  have h := harmonic_normalization P f hf h0 (k+m)
  rw [Nat.add_comm k m] at h
  rw [Nat.add_comm k m, h]
  ring

theorem dominated_error (P : DifferentialGraph) (f : (n : ℕ) → Fin (P.width n) → ℝ)
    (hf : Harmonic P f) (h0 : normalized P f) (hn : nonnegative P f)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ n x, f n x ≤ C * plancherel P n x)
    (k m : ℕ) (x : Fin (P.width k)) (hkm : k ≤ m) :
    (f k x - plancherel P k x)^2 ≤ C^2 *
      ((∑ i ∈ range k, coefficient P k x i) / ((m+1 : ℕ) : ℝ)) := by
  have hpair := residual_pairing P f hf h0 k m x
  have hc := sum_mul_sq_le_sq_mul_sq univ (residual P k m x)
    (layer P (k+m) (globalFunction P f))
  have hc' : (inner (residual P k m x) (layer P (k+m) (globalFunction P f)))^2 ≤
    inner (residual P k m x) (residual P k m x) *
      (∑ y : Fin (P.width (k+m)), (f (k+m) y)^2) := by
    simpa only [inner, layer, globalFunction, pow_two] using hc
  rw [hpair] at hc' 
  have ha : 0 ≤ inner (residual P k m x) (residual P k m x) := by
    unfold inner
    exact sum_nonneg (fun y hy => mul_self_nonneg _)
  have hr := residual_bound P k m x hkm
  have hfn := harmonic_sq_bound P f hn C hC hb (k+m)
  have hfn' : (∑ y : Fin (P.width (k+m)), (f (k+m) y)^2) ≤ C^2 / (m+k).factorial := by
    simpa only [Nat.add_comm m k] using hfn
  have hstep := mul_le_mul_of_nonneg_left hfn' ha
  have hstep' := mul_le_mul_of_nonneg_left hr (sq_nonneg C)
  have hcalc : inner (residual P k m x) (residual P k m x) *
      (C^2 / (m+k).factorial) = C^2 *
      (inner (residual P k m x) (residual P k m x) / (m+k).factorial) := by ring
  rw [hcalc] at hstep
  exact hc'.trans (hstep.trans hstep')

open Filter

theorem dominated_unique (P : DifferentialGraph) (f : (n : ℕ) → Fin (P.width n) → ℝ)
    (hf : Harmonic P f) (h0 : normalized P f) (hn : nonnegative P f)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ n x, f n x ≤ C * plancherel P n x)
    (k : ℕ) (x : Fin (P.width k)) : f k x = plancherel P k x := by
  let E : ℝ := ∑ i ∈ range k, coefficient P k x i
  have hlim : Tendsto (fun m : ℕ => C^2 * (E / ((m+1 : ℕ) : ℝ))) atTop (nhds 0) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C^2 * E)
    simpa only [Nat.cast_add, Nat.cast_one, mul_zero, div_eq_mul_inv, one_mul, mul_assoc] using ht
  have hs : (f k x - plancherel P k x)^2 ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop k] with m hm
    exact dominated_error P f hf h0 hn C hC hb k m x hm
  have hz : f k x - plancherel P k x = 0 := sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _))
  linarith

end OMA.P_mo_376320

open OMA.P_mo_376320

theorem OMA.solution : type_of% @OMA.S_mo_376320.main := by
  intro P f g s hs hs1 hf0 hg0 hfn hgn hf hg hmix n x
  have hs' : 0 < 1-s := by linarith
  have hfb : ∀ k y, f k y ≤ (1/s) * plancherel P k y := by
    intro k y
    have h := hmix k y
    have hg' := hgn k y
    have hp := mul_nonneg (le_of_lt hs') hg'
    have hle : s * f k y ≤ plancherel P k y := by linarith
    have := (le_div_iff₀ hs).2 (by simpa [mul_comm] using hle)
    simpa [div_eq_mul_inv, mul_comm] using this
  have hgb : ∀ k y, g k y ≤ (1/(1-s)) * plancherel P k y := by
    intro k y
    have h := hmix k y
    have hf' := hfn k y
    have hp := mul_nonneg (le_of_lt hs) hf'
    have hle : (1-s) * g k y ≤ plancherel P k y := by linarith
    have := (le_div_iff₀ hs').2 (by simpa [mul_comm] using hle)
    simpa [div_eq_mul_inv, mul_comm] using this
  constructor
  · exact (dominated_unique P f hf hf0 hfn (1/s) (by positivity) hfb n x).symm
  · exact (dominated_unique P g hg hg0 hgn (1/(1-s)) (by positivity) hgb n x).symm

