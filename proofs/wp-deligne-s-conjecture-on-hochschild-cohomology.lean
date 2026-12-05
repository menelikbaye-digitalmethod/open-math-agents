import OMAStatements.S_wp_deligne_s_conjecture_on_hochschild_cohomology

open scoped BigOperators
open OMA.S_wp_deligne_s_conjecture_on_hochschild_cohomology

namespace DeligneDisproof

universe u

private def scalar {A : Type u} [Ring A] (c : A) : Cochains A
  | 0 => fun _ => c
  | _ + 1 => 0

private theorem scalar_hasDegree {A : Type u} [Ring A] (c : A) : HasDegree (scalar c) 0 := by
  constructor
  · intro n
    cases n with
    | zero =>
      exact ⟨⟨MultilinearMap.constOfIsEmpty ℤ (fun _ : Fin 0 => A) c, rfl⟩, fun _ i => i.elim0⟩
    | succ n =>
      exact ⟨⟨0, rfl⟩, fun _ _ _ => rfl⟩
  · intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => rfl

private theorem twice_scalar {A : Type u} [Ring A] {c : A} (hc : (2 : ℤ) • c = 0) :
    (2 : ℤ) • scalar c = 0 := by
  funext n v
  cases n with
  | zero => exact hc
  | succ n => simp [scalar]

private theorem diff_scalar_one {A : Type u} [Ring A] (c : A) (v : Fin 1 → A) :
    differential (scalar c) 1 v = v 0 * c - c * v 0 := by
  change v 0 * c + 0 + (-1 : ℤ) ^ (1 : ℕ) • (c * v 0) = _
  simp [sub_eq_add_neg]

private theorem value_scalar_nonempty {A : Type u} [Ring A] (c : A) (l : List A) (hl : l ≠ []) :
    cochainValue (scalar c) l = 0 := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons => rfl

private theorem diff_scalar_many {A : Type u} [Ring A] (c : A) (n : ℕ) (v : Fin (n + 2) → A) :
    differential (scalar c) (n + 2) v = 0 := by
  have first : cochainValue (scalar c) (List.ofFn v).tail = 0 :=
    value_scalar_nonempty c _ (by
      intro h
      have hlen := congrArg List.length h
      simp only [List.length_tail, List.length_ofFn, List.length_nil] at hlen
      omega)
  have last : cochainValue (scalar c) ((List.ofFn v).take (n + 1)) = 0 :=
    value_scalar_nonempty c _ (by
      intro h
      have hlen := congrArg List.length h
      simp only [List.length_take, List.length_ofFn, List.length_nil] at hlen
      omega)
  have middle (i : ℕ) (a : A) :
      cochainValue (scalar c) ((List.ofFn v).take i ++ [a] ++ (List.ofFn v).drop (i + 2)) = 0 :=
    value_scalar_nonempty c _ (by simp)
  simp only [differential, first, last, middle, mul_zero, zero_mul, smul_zero, Finset.sum_const_zero,
    add_zero]

private theorem diff_scalar_divisible {A : Type u} [Ring A] (c : A)
    (hc : ∀ z : A, ∃ t : A, z * c - c * z = (2 : ℤ) • t) :
    ∃ f : Cochains A, differential (scalar c) = (2 : ℤ) • f := by
  classical
  let f : Cochains A
    | 1 => fun v => (hc (v 0)).choose
    | _ => 0
  refine ⟨f, ?_⟩
  funext n v
  change differential (scalar c) n v = (2 : ℤ) • f n v
  rcases n with _ | _ | n
  · simp [differential, f]
  · change differential (scalar c) 1 v = (2 : ℤ) • (hc (v 0)).choose
    rw [diff_scalar_one]
    exact (hc (v 0)).choose_spec
  · change differential (scalar c) (n + 2) v = (2 : ℤ) • (0 : A)
    rw [diff_scalar_many, smul_zero]

private theorem edge_isCell : IsCell 2 [[0, 1], [1, 0]] := by
  unfold IsCell cellDegree orderAt
  decide

private theorem vertex_isCell : IsCell 2 [[0, 1]] := by
  unfold IsCell cellDegree orderAt
  decide

-- A factor of two can be moved to the coordinate killed by two.
private theorem vanish_of_smul {M : Type u} [AddCommGroup M]
    (T : MultilinearMap ℤ (fun _ : Fin 2 => M) M) (x : Fin 2 → M)
    {i j : Fin 2} (hij : i ≠ j) (z : M) (h : (2 : ℤ) • x j = 0) :
    T (Function.update x i ((2 : ℤ) • z)) = 0 := by
  rw [T.map_update_smul]
  let y := Function.update x i z
  have hy : (2 : ℤ) • y j = 0 := by
    simpa only [y, Function.update_of_ne (Ne.symm hij)] using h
  have hmap := T.map_update_smul y j (2 : ℤ) (y j)
  rw [hy, T.map_update_zero, Function.update_eq_self] at hmap
  exact hmap.symm

private theorem no_action {A : Type u} [Ring A] (T : CellAction A) (hT : IsAction T) (a b : A)
    (ha : (2 : ℤ) • a = 0) (hb : (2 : ℤ) • b = 0)
    (haComm : ∀ z : A, ∃ t : A, z * a - a * z = (2 : ℤ) • t)
    (hbComm : ∀ z : A, ∃ t : A, z * b - b * z = (2 : ℤ) • t)
    (hab : b * a ≠ a * b) : False := by
  rcases hT with ⟨_, _, _, hcell, _, hcup⟩
  let x : Fin 2 → Cochains A := ![scalar a, scalar b]
  let d : Fin 2 → ℕ := fun _ => 0
  have hx : ∀ i, HasDegree (x i) (d i) := by
    intro i
    fin_cases i
    · exact scalar_hasDegree a
    · exact scalar_hasDegree b
  let edge : Cell := [[0, 1], [1, 0]]
  obtain ⟨_, _, hdiff⟩ := hcell 2 edge edge_isCell d x hx
  obtain ⟨_, hequiv, _⟩ := hcell 2 [[0, 1]] vertex_isCell d x hx
  obtain ⟨f, hf⟩ := diff_scalar_divisible a haComm
  obtain ⟨g, hg⟩ := diff_scalar_divisible b hbComm
  have hzero (i : Fin 2) : T 2 edge (Function.update x i (differential (x i))) = 0 := by
    fin_cases i
    · change T 2 edge (Function.update x 0 (differential (scalar a))) = 0
      rw [hf]
      exact vanish_of_smul (T 2 edge) x (i := 0) (j := 1) (by decide) f (twice_scalar hb)
    · change T 2 edge (Function.update x 1 (differential (scalar b))) = 0
      rw [hg]
      exact vanish_of_smul (T 2 edge) x (i := 1) (j := 0) (by decide) g (twice_scalar ha)
  -- The two ordered vertices are the faces of the edge.
  simp only [hzero, smul_zero, Finset.sum_const_zero, add_zero] at hdiff
  change differential (T 2 edge x) =
    ∑ j : Fin 2, (-1 : ℤ) ^ j.val • T 2 (edge.eraseIdx j.val) x at hdiff
  rw [Fin.sum_univ_two] at hdiff
  have hboundary : differential (T 2 edge x) = T 2 [[1, 0]] x - T 2 [[0, 1]] x := by
    change differential (T 2 edge x) =
      (-1 : ℤ) ^ (0 : ℕ) • T 2 [[1, 0]] x + (-1 : ℤ) ^ (1 : ℕ) • T 2 [[0, 1]] x at hdiff
    simpa [sub_eq_add_neg] using hdiff
  let swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hrel : relabelCell swap [[0, 1]] = [[1, 0]] := by decide
  have hsign : koszulSign swap d = 1 := by simp [koszulSign, d]
  have hswap := hequiv swap
  rw [hrel, hsign, one_smul] at hswap
  have hcupab : T 2 [[0, 1]] x = cup 0 0 (scalar a) (scalar b) :=
    hcup 0 0 x (hx 0) (hx 1)
  have hswap0 : (x ∘ swap.symm) 0 = scalar b := by
    change x ((Equiv.swap (0 : Fin 2) 1).symm 0) = _
    rw [Equiv.symm_swap, Equiv.swap_apply_left]
    rfl
  have hswap1 : (x ∘ swap.symm) 1 = scalar a := by
    change x ((Equiv.swap (0 : Fin 2) 1).symm 1) = _
    rw [Equiv.symm_swap, Equiv.swap_apply_right]
    rfl
  have hcupba : T 2 [[1, 0]] x = cup 0 0 (scalar b) (scalar a) := by
    have h0 : HasDegree ((x ∘ swap.symm) 0) 0 := hswap0.symm ▸ scalar_hasDegree b
    have h1 : HasDegree ((x ∘ swap.symm) 1) 0 := hswap1.symm ▸ scalar_hasDegree a
    rw [hswap, hcup 0 0 (x ∘ swap.symm) h0 h1, hswap0, hswap1]
  rw [hcupab, hcupba] at hboundary
  have hcomm : (0 : A) = b * a - a * b :=
    congrArg (fun c : Cochains A => c 0 Fin.elim0) hboundary
  exact hab (sub_eq_zero.mp hcomm.symm)

private def CounterRing := ZMod 4 × ZMod 2 × ZMod 2
private instance : AddCommGroup CounterRing :=
  inferInstanceAs (AddCommGroup (ZMod 4 × ZMod 2 × ZMod 2))
private instance : Fintype CounterRing :=
  inferInstanceAs (Fintype (ZMod 4 × ZMod 2 × ZMod 2))
private instance : DecidableEq CounterRing :=
  inferInstanceAs (DecidableEq (ZMod 4 × ZMod 2 × ZMod 2))

-- The first generator times the second is 2 in the scalar coordinate.
private def counterMul (a b : CounterRing) : CounterRing :=
  (a.1 * b.1 + 2 * a.2.1.val * b.2.2.val,
    (a.1.val : ZMod 2) * b.2.1 + (b.1.val : ZMod 2) * a.2.1,
    (a.1.val : ZMod 2) * b.2.2 + (b.1.val : ZMod 2) * a.2.2)

private def counterOne : CounterRing := (1, 0, 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem assoc : ∀ a b c, counterMul (counterMul a b) c = counterMul a (counterMul b c) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem leftDistrib : ∀ a b c, counterMul a (b + c) = counterMul a b + counterMul a c := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem rightDistrib : ∀ a b c, counterMul (a + b) c = counterMul a c + counterMul b c := by decide

private instance : Ring CounterRing :=
  { (inferInstance : AddCommGroup CounterRing) with
    mul := counterMul
    one := counterOne
    mul_assoc := assoc
    one_mul := by decide
    mul_one := by decide
    left_distrib := leftDistrib
    right_distrib := rightDistrib
    zero_mul := by decide
    mul_zero := by decide }

private def leftGenerator : CounterRing := (0, 1, 0)
private def rightGenerator : CounterRing := (0, 0, 1)

private theorem twice_left : (2 : ℤ) • leftGenerator = 0 := by decide
private theorem twice_right : (2 : ℤ) • rightGenerator = 0 := by decide
private theorem noncommuting : rightGenerator * leftGenerator ≠ leftGenerator * rightGenerator :=
  by decide
private theorem left_commutator :
    ∀ z : CounterRing, ∃ t : CounterRing,
      z * leftGenerator - leftGenerator * z = (2 : ℤ) • t := by decide
private theorem right_commutator :
    ∀ z : CounterRing, ∃ t : CounterRing,
      z * rightGenerator - rightGenerator * z = (2 : ℤ) • t := by decide

end DeligneDisproof

open DeligneDisproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_deligne_s_conjecture_on_hochschild_cohomology.main) := by
  rintro ⟨action, haction, _⟩
  let A := ULift CounterRing
  let a : A := ULift.up leftGenerator
  let b : A := ULift.up rightGenerator
  refine no_action (action A) (haction A) a b ?_ ?_ ?_ ?_ ?_
  · exact congrArg ULift.up twice_left
  · exact congrArg ULift.up twice_right
  · intro z
    obtain ⟨t, ht⟩ := left_commutator z.down
    exact ⟨ULift.up t, congrArg ULift.up ht⟩
  · intro z
    obtain ⟨t, ht⟩ := right_commutator z.down
    exact ⟨ULift.up t, congrArg ULift.up ht⟩
  · intro h
    exact noncommuting (congrArg ULift.down h)
