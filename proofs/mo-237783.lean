import OMAStatements.S_mo_237783
import Mathlib

/-!
Swan's theorem: `ℚ ⊗ P` is a free `ℚG`-module

Proof of `OMA.S_mo_237783.main`. Let `G` be finite, `R = ℤG`, `A = ℚG`, and `P` a finitely
generated projective `R`-module, `V = ℚ ⊗[ℤ] P` with its `A`-module structure.

Step 1 (splitting). Choose a surjection `π : R^n → P` and a section `s` with `π ∘ s = id`.
The `R`-linear idempotent `s ∘ π` of `R^n` gives a matrix `M` over `R` with `M * M = M`;
writing `M = ∑_h A_h h` with integer matrices `A_h`, idempotence reads
`∑_h A_h * A_(h⁻¹ g) = A_g` for every `g` (namespace `SwanFIN`, lemma `hA_of`).

Step 2 (Hattori-Stallings trace vanishes off the identity, namespace `SwanNK`).
For `g ≠ 1`, the sum `z` of `trace A_h` over the conjugacy class of `g` is zero.
Expanding `M = M^N` with `N = p^s` gives `z` as a sum of `trace (A_(w 0) ⋯ A_(w (N-1)))` over
words `w` of length `N` whose product lies in the class of `g` (lemma `expand`). This sum
is invariant under cyclic rotation of words (trace and conjugacy are rotation invariant).
Take a prime `p` dividing the order of `g`. A word fixed by rotation by `p^t` positions has
product equal to a `p^(s-t)`-th power, whose order is prime to `p` once `p^(s-t) > |G|`; so
no such word has its product conjugate to `g`. Hence every relevant word has minimal period
divisible by `p^(t+1)`, and summing over rotation orbits shows `p^(t+1) ∣ z` (lemma
`orbit_dvd`). As `t` is arbitrary, `z = 0` (theorem `necklace`).

Step 3 (dimensions of Hom spaces, namespaces `SwanHM`, `SwanP3`, `SwanP4`).
`V` is an `A`-linear retract of `A^n` (maps `αmap`, `βmap`, with `βmap ∘ αmap = id`).
For any finite-dimensional `A`-module `X`, `Hom_A(V, X)` is a retract of `X^n`, so its
dimension is the trace of the block operator `y ↦ (∑_j M_ij • y_j)_i`, which equals
`∑_h trace(A_h) χ_X(h)` where `χ_X` is the character of `X`. Since `χ_X` is a class function
and the class sums of `trace A_h` vanish off the identity, this is `t · dim X` with
`t = trace A_1`. The same computation gives `r · dim X` for `Hom_A(A^r, X)`. Taking
`X = A` shows `t ≥ 0`; put `r = t`.

Step 4 (classification, namespace `SwanCL`). By Maschke's theorem every `A`-module is
semisimple. Two finite-dimensional `A`-modules with equal Hom dimensions into every
finite-dimensional module are isomorphic: by induction on dimension, split off a simple
submodule `S` of one, find a nonzero (hence surjective and split) map from the other onto
`S`, and cancel `S` from both Hom dimension counts. Hence `V ≅ A^r`, so `V` is free.
-/




open Fin.NatCast

namespace SwanNK

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {n : Type*} [Fintype n] [DecidableEq n]

def gp {N : ℕ} (w : Fin N → G) : G := (List.ofFn w).prod

def mp (A : G → Matrix n n ℤ) {N : ℕ} (w : Fin N → G) : Matrix n n ℤ :=
  (List.ofFn (fun i => A (w i))).prod

theorem gp_cons {N : ℕ} (h : G) (w : Fin N → G) : gp (Fin.cons h w : Fin (N+1) → G) = h * gp w := by
  simp [gp, List.ofFn_succ]

theorem mp_cons (A : G → Matrix n n ℤ) {N : ℕ} (h : G) (w : Fin N → G) :
    mp A (Fin.cons h w : Fin (N+1) → G) = A h * mp A w := by
  simp [mp, List.ofFn_succ]

theorem expand (A : G → Matrix n n ℤ) (hA : ∀ g, ∑ h, A h * A (h⁻¹ * g) = A g) :
    ∀ (M : ℕ) (g : G), ∑ w : Fin (M + 1) → G, (if gp w = g then mp A w else 0) = A g := by
  intro M
  induction M with
  | zero =>
    intro g
    rw [← (Equiv.funUnique (Fin 1) G).symm.sum_comp]
    simp [gp, mp]
  | succ M ih =>
    intro g
    rw [← (Fin.consEquiv (fun _ : Fin (M + 2) => G)).sum_comp]
    rw [Fintype.sum_prod_type]
    have key : ∀ (x : G) (y : Fin (M + 1) → G),
        (Fin.consEquiv fun _ : Fin (M + 2) => G) (x, y) = Fin.cons x y := fun _ _ => rfl
    simp only [key, gp_cons, mp_cons]
    rw [← hA g]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← ih (h⁻¹ * g), Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : gp w = h⁻¹ * g
    · rw [if_pos hw, if_pos (by rw [hw]; group)]
    · rw [if_neg hw, if_neg (fun h' => hw (by rw [← h']; group)), mul_zero]


/-- rotation of words -/
def rot (M : ℕ) (X : Type*) : Equiv.Perm (Fin (M + 1) → X) where
  toFun w i := w (i + 1)
  invFun w i := w (i - 1)
  left_inv w := funext fun i => by simp
  right_inv w := funext fun i => by simp

theorem ofFn_rot {X : Type*} (M : ℕ) (w : Fin (M + 1) → X) :
    List.ofFn (rot M X w) = List.ofFn (fun i : Fin M => w i.succ) ++ [w 0] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  congr 2
  · funext i
    show w (i.castSucc + 1) = w i.succ
    rw [Fin.coeSucc_eq_succ]
  · show w (Fin.last M + 1) = w 0
    rw [Fin.last_add_one]

theorem gp_rot (M : ℕ) (w : Fin (M + 1) → G) : gp (rot M G w) = (w 0)⁻¹ * gp w * w 0 := by
  rw [gp, gp, ofFn_rot, List.ofFn_succ]
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one]
  group

theorem trace_mp_rot (A : G → Matrix n n ℤ) (M : ℕ) (w : Fin (M + 1) → G) :
    (mp A (rot M G w)).trace = (mp A w).trace := by
  have h1 : mp A (rot M G w) = (List.ofFn (fun i : Fin M => A (w i.succ))).prod * A (w 0) := by
    have := ofFn_rot M (fun i => A (w i))
    simp only [mp]
    rw [show (fun i => A (rot M G w i)) = rot M _ (fun i => A (w i)) from rfl, this]
    simp
  have h2 : mp A w = A (w 0) * (List.ofFn (fun i : Fin M => A (w i.succ))).prod := by
    simp [mp, List.ofFn_succ]
  rw [h1, h2, Matrix.trace_mul_comm]

theorem rot_iterate (M : ℕ) {X : Type*} (k : ℕ) (w : Fin (M + 1) → X) :
    (rot M X)^[k] w = fun i => w (i + (k : Fin (M + 1))) := by
  induction k generalizing w with
  | zero => funext i; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    funext i
    show w (i + k + 1) = _
    push_cast
    rw [add_assoc]

theorem ofFn_eq_range {X : Type*} (M : ℕ) (w : Fin (M + 1) → X) :
    List.ofFn w = (List.range (M + 1)).map (fun j : ℕ => w (j : Fin (M + 1))) := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    congr 1
    ext
    simp only [Fin.val_natCast]
    rw [Nat.mod_eq_of_lt (by simpa using h1)]

theorem range_prod_periodic {X : Type*} [Monoid X] (f : ℕ → X) (k : ℕ)
    (hf : ∀ j, f (j + k) = f j) (a : ℕ) :
    ((List.range (k * a)).map f).prod = ((List.range k).map f).prod ^ a := by
  have hf' : ∀ m j, f (k * m + j) = f j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => intro j; rw [Nat.mul_succ, show k * m + k + j = (k * m + j) + k by ring, hf, ih]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ, List.range_add, List.map_append, List.prod_append, ih, pow_succ,
      List.map_map]
    congr 3
    funext j
    exact hf' a j

theorem not_dvd_orderOf_pow {p : ℕ} (hp : p.Prime) (y : G) (b : ℕ)
    (hb : Fintype.card G < p ^ b) : ¬ p ∣ orderOf (y ^ (p ^ b)) := by
  obtain ⟨j, m, hm, ho⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos y).ne' p hp.ne_one
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at ho; exact absurd ho (orderOf_pos y).ne'
    · exact h
  have h1 : p ^ j ≤ orderOf y := by rw [ho]; exact Nat.le_mul_of_pos_right _ hm0
  have h2 : orderOf y ≤ Fintype.card G := orderOf_le_card_univ
  have hjb : j < b := by
    by_contra h
    have := Nat.pow_le_pow_right hp.pos (not_lt.mp h)
    omega
  have hpow : (y ^ (p ^ b)) ^ m = 1 := by
    rw [← pow_mul, orderOf_dvd_iff_pow_eq_one.mp]
    rw [ho]
    exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p hjb.le) m
  intro hd
  exact hm (dvd_trans hd (orderOf_dvd_of_pow_eq_one hpow))

theorem orbit_dvd {X : Type*} [Fintype X] (σ : Equiv.Perm X) (F : X → ℤ)
    (hF : ∀ x, F (σ x) = F x) (q : ℕ)
    (hq : ∀ x, F x ≠ 0 → q ∣ Function.minimalPeriod σ x) : (q : ℤ) ∣ ∑ x, F x := by
  classical
  have hFinv : ∀ x, F (σ⁻¹ x) = F x := fun x => by
    have := hF (σ⁻¹ x)
    simpa using this.symm
  have hzpow : ∀ (k : ℤ) x, F ((σ ^ k) x) = F x := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih => intro x; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hF]
    | pred k ih => intro x; rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hFinv]
  rw [← (MulAction.selfEquivSigmaOrbits (Subgroup.zpowers σ) X).symm.sum_comp,
    Fintype.sum_sigma]
  apply Finset.dvd_sum
  intro ω _
  set x0 := Quotient.out ω
  have hconst : ∀ y : MulAction.orbit (Subgroup.zpowers σ) x0,
      F ((MulAction.selfEquivSigmaOrbits (Subgroup.zpowers σ) X).symm ⟨ω, y⟩) = F x0 := by
    rintro ⟨y, hy⟩
    obtain ⟨⟨g, hg⟩, rfl⟩ := hy
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact hzpow k x0
  rw [Finset.sum_congr rfl (fun y _ => hconst y), Finset.sum_const, Finset.card_univ]
  by_cases h0 : F x0 = 0
  · simp [h0]
  · apply Dvd.dvd.mul_right
    have := hq x0 h0
    rw [show (⇑σ : X → X) = (σ • ·) from rfl, MulAction.minimalPeriod_eq_card] at this
    exact_mod_cast this


theorem orderOf_eq_of_isConj {a b : G} (h : IsConj a b) : orderOf a = orderOf b := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  rw [← hc, show c * a * c⁻¹ = MulAut.conj c a from rfl, MulEquiv.orderOf_eq]

open Classical in
theorem necklace (A : G → Matrix n n ℤ) (hA : ∀ g, ∑ h, A h * A (h⁻¹ * g) = A g) (g : G)
    (hg : g ≠ 1) : ∑ h ∈ Finset.univ.filter (fun h => IsConj h g), (A h).trace = 0 := by
  set z := ∑ h ∈ Finset.univ.filter (fun h => IsConj h g), (A h).trace with hzdef
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := orderOf g)
    (fun h => hg (orderOf_eq_one_iff.mp h))
  suffices H : ∀ t : ℕ, (p : ℤ) ^ (t + 1) ∣ z by
    by_contra hz
    have h1 := Int.natAbs_dvd_natAbs.mpr (H z.natAbs)
    rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) h1
    have h3 : z.natAbs < p ^ z.natAbs := Nat.lt_pow_self hp.one_lt
    have h4 : p ^ z.natAbs ≤ p ^ (z.natAbs + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  intro t
  set b := Fintype.card G
  obtain ⟨M, hM⟩ : ∃ M, p ^ (t + b) = M + 1 :=
    ⟨p ^ (t + b) - 1, by have := pow_pos hp.pos (t + b); omega⟩
  let F : (Fin (M + 1) → G) → ℤ := fun w => if IsConj (gp w) g then (mp A w).trace else 0
  have htr : ∀ h, (A h).trace = ∑ w : Fin (M + 1) → G, if gp w = h then (mp A w).trace else 0 := by
    intro h
    rw [← expand A hA M h, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  have hz : z = ∑ w, F w := by
    rw [hzdef, Finset.sum_filter]
    calc ∑ h, (if IsConj h g then (A h).trace else 0)
        = ∑ h, ∑ w : Fin (M + 1) → G,
            (if gp w = h then (if IsConj h g then (mp A w).trace else 0) else 0) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          by_cases hh : IsConj h g
          · rw [if_pos hh, htr h]
            exact Finset.sum_congr rfl fun w _ => by rw [if_pos hh]
          · rw [if_neg hh]
            symm
            exact Finset.sum_eq_zero fun w _ => by rw [if_neg hh]; simp
      _ = ∑ w : Fin (M + 1) → G, ∑ h,
            (if gp w = h then (if IsConj h g then (mp A w).trace else 0) else 0) :=
          Finset.sum_comm
      _ = ∑ w, F w := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_ite_eq]
          simp [F]
  rw [hz]
  apply orbit_dvd (rot M G) F
  · intro w
    simp only [F]
    have hc : IsConj (gp (rot M G w)) (gp w) := by
      rw [gp_rot]
      exact isConj_iff.mpr ⟨w 0, by group⟩
    have : IsConj (gp (rot M G w)) g ↔ IsConj (gp w) g :=
      ⟨fun h => hc.symm.trans h, fun h => hc.trans h⟩
    rw [if_congr this (trace_mp_rot A M w) rfl]
  · intro w hw
    have hc : IsConj (gp w) g := by
      by_contra h
      exact hw (by simp only [F]; rw [if_neg h])
    have hper : Function.IsPeriodicPt (rot M G) (M + 1) w := by
      show (rot M G)^[M + 1] w = w
      rw [rot_iterate]
      funext i
      simp
    have hd := hper.minimalPeriod_dvd
    have hd' : Function.minimalPeriod (rot M G) w ∣ p ^ (t + b) := by rw [hM]; exact hd
    obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow hp).1 hd'
    rw [hjeq]
    apply Nat.pow_dvd_pow
    by_contra hjt
    have hjt' : j ≤ t := by omega
    have hper2 : Function.IsPeriodicPt (rot M G) (p ^ t) w := by
      have h0 := Function.isPeriodicPt_minimalPeriod (rot M G) w
      rw [hjeq] at h0
      have := h0.mul_const (p ^ (t - j))
      rwa [← pow_add, Nat.add_sub_cancel' hjt'] at this
    have hfix : ∀ i : Fin (M + 1), w (i + ((p ^ t : ℕ) : Fin (M + 1))) = w i := by
      intro i
      have h2 : (rot M G)^[p ^ t] w = w := hper2
      rw [rot_iterate] at h2
      exact congrFun h2 i
    let f : ℕ → G := fun j => w (j : Fin (M + 1))
    have hf : ∀ j, f (j + p ^ t) = f j := by
      intro j
      simp only [f, Nat.cast_add]
      exact hfix _
    have hgp : gp w = ((List.range (p ^ t)).map f).prod ^ (p ^ b) := by
      rw [gp, ofFn_eq_range]
      show ((List.range (M + 1)).map f).prod = _
      have hM' : M + 1 = p ^ t * p ^ b := by rw [← hM, pow_add]
      rw [hM']
      exact range_prod_periodic f (p ^ t) hf (p ^ b)
    have h1 := not_dvd_orderOf_pow hp ((List.range (p ^ t)).map f).prod b
      (Nat.lt_pow_self hp.one_lt)
    rw [← hgp, orderOf_eq_of_isConj hc] at h1
    exact h1 hpd

end SwanNK



open Module

namespace SwanHM

section Hom
variable {A : Type*} [Ring A] [Algebra ℚ A]
variable {V : Type*} [AddCommGroup V] [Module A V]
variable {X : Type*} [AddCommGroup X] [Module ℚ X] [Module A X] [IsScalarTower ℚ A X]
variable {n : ℕ}

def Ψ (β : (Fin n → A) →ₗ[A] V) : (V →ₗ[A] X) →ₗ[ℚ] (Fin n → X) where
  toFun φ i := φ (β (Pi.single i 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Θ (α : V →ₗ[A] (Fin n → A)) : (Fin n → X) →ₗ[ℚ] (V →ₗ[A] X) where
  toFun y := (Fintype.linearCombination A y) ∘ₗ α
  map_add' y z := by
    refine LinearMap.ext fun v => ?_
    show ∑ j, (α v) j • (y + z) j = ∑ j, (α v) j • y j + ∑ j, (α v) j • z j
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    refine LinearMap.ext fun v => ?_
    show ∑ j, (α v) j • (c • y) j = c • ∑ j, (α v) j • y j
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply]
    exact smul_comm _ _ _

theorem sum_single_eq (x : Fin n → A) : ∑ j, x j • (Pi.single j 1 : Fin n → A) = x := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem Θ_Ψ (α : V →ₗ[A] (Fin n → A)) (β : (Fin n → A) →ₗ[A] V)
    (h : β ∘ₗ α = LinearMap.id) : (Θ (X := X) α) ∘ₗ (Ψ β) = LinearMap.id := by
  ext φ v
  have hv : β (α v) = v := LinearMap.congr_fun h v
  simp only [LinearMap.comp_apply, Θ, Ψ, LinearMap.coe_mk, AddHom.coe_mk,
    Fintype.linearCombination_apply, LinearMap.id_apply]
  calc ∑ j, (α v) j • φ (β (Pi.single j 1)) = φ (β (∑ j, (α v) j • Pi.single j 1)) := by
        simp [map_sum, map_smul]
    _ = φ v := by rw [sum_single_eq, hv]

/-- block operator -/
def T (m : Fin n → Fin n → A) : (Fin n → X) →ₗ[ℚ] (Fin n → X) :=
  ∑ i, ∑ j, (LinearMap.single ℚ (fun _ : Fin n => X) i) ∘ₗ
    (Algebra.lsmul ℚ ℚ X (m i j)) ∘ₗ (LinearMap.proj j)

theorem T_apply (m : Fin n → Fin n → A) (y : Fin n → X) (i : Fin n) :
    T m y i = ∑ j, m i j • y j := by
  simp only [T, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_apply, Ne.symm hb]
  · simp

theorem trace_T [FiniteDimensional ℚ X] (m : Fin n → Fin n → A) :
    LinearMap.trace ℚ (Fin n → X) (T m) = ∑ i, LinearMap.trace ℚ X (Algebra.lsmul ℚ ℚ X (m i i)) := by
  simp only [T, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc,
      LinearMap.proj_comp_single_same, LinearMap.id_comp]
  · intro j _ hj
    rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc,
      LinearMap.proj_comp_single_ne (R := ℚ) (φ := fun _ : Fin n => X) j i hj, LinearMap.zero_comp, map_zero]
  · simp

theorem finrank_hom [FiniteDimensional ℚ X] (α : V →ₗ[A] (Fin n → A))
    (β : (Fin n → A) →ₗ[A] V) (h : β ∘ₗ α = LinearMap.id) :
    (finrank ℚ (V →ₗ[A] X) : ℚ) =
      ∑ i, LinearMap.trace ℚ X (Algebra.lsmul ℚ ℚ X (α (β (Pi.single i 1)) i)) := by
  have hinj : Function.Injective (Ψ (X := X) β) := by
    intro φ ψ hφψ
    have := congrArg (Θ (X := X) α) hφψ
    have h2 := Θ_Ψ (X := X) α β h
    simpa [← LinearMap.comp_apply, h2] using this
  haveI : Module.Finite ℚ (V →ₗ[A] X) := Module.Finite.of_injective _ hinj
  rw [← LinearMap.trace_id, ← Θ_Ψ (X := X) α β h, LinearMap.trace_comp_comm']
  have : (Ψ (X := X) β) ∘ₗ (Θ α) = T (fun i j => α (β (Pi.single i 1)) j) := by
    apply LinearMap.ext
    intro y
    funext i
    rw [T_apply]
    simp [Θ, Ψ, Fintype.linearCombination_apply]
  rw [this, trace_T]

end Hom

end SwanHM



open Module

namespace SwanCL

universe u a b c

variable (G : Type u) [Group G] [Finite G]


example : IsSemisimpleRing (MonoidAlgebra ℚ G) := inferInstance

theorem fd_hom (M : Type a) (X : Type c) [AddCommGroup M] [Module ℚ M] [Module (MonoidAlgebra ℚ G) M]
    [IsScalarTower ℚ (MonoidAlgebra ℚ G) M] [FiniteDimensional ℚ M]
    [AddCommGroup X] [Module ℚ X] [Module (MonoidAlgebra ℚ G) X] [IsScalarTower ℚ (MonoidAlgebra ℚ G) X] [FiniteDimensional ℚ X] :
    FiniteDimensional ℚ (M →ₗ[(MonoidAlgebra ℚ G)] X) := by
  let f : (M →ₗ[(MonoidAlgebra ℚ G)] X) →ₗ[ℚ] (M →ₗ[ℚ] X) :=
    { toFun := fun φ => φ.restrictScalars ℚ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective f ?_
  intro φ ψ h
  ext v
  exact LinearMap.congr_fun h v

theorem fd_sub (M : Type a) [AddCommGroup M] [Module ℚ M] [Module (MonoidAlgebra ℚ G) M]
    [IsScalarTower ℚ (MonoidAlgebra ℚ G) M] [FiniteDimensional ℚ M] (S : Submodule (MonoidAlgebra ℚ G) M) :
    FiniteDimensional ℚ S :=
  Module.Finite.of_injective ((S.subtype).restrictScalars ℚ) Subtype.val_injective

theorem hom_equiv (M M' : Type*) (X : Type c) [AddCommGroup M] [Module (MonoidAlgebra ℚ G) M]
    [AddCommGroup M'] [Module (MonoidAlgebra ℚ G) M']
    [AddCommGroup X] [Module ℚ X] [Module (MonoidAlgebra ℚ G) X] [IsScalarTower ℚ (MonoidAlgebra ℚ G) X]
    (e : M ≃ₗ[(MonoidAlgebra ℚ G)] M') : finrank ℚ (M →ₗ[(MonoidAlgebra ℚ G)] X) = finrank ℚ (M' →ₗ[(MonoidAlgebra ℚ G)] X) :=
  (LinearEquiv.congrLeft X ℚ e).finrank_eq

theorem hom_prod (S K : Type*) (X : Type c) [AddCommGroup S] [Module ℚ S] [Module (MonoidAlgebra ℚ G) S]
    [IsScalarTower ℚ (MonoidAlgebra ℚ G) S] [FiniteDimensional ℚ S]
    [AddCommGroup K] [Module ℚ K] [Module (MonoidAlgebra ℚ G) K]
    [IsScalarTower ℚ (MonoidAlgebra ℚ G) K] [FiniteDimensional ℚ K]
    [AddCommGroup X] [Module ℚ X] [Module (MonoidAlgebra ℚ G) X] [IsScalarTower ℚ (MonoidAlgebra ℚ G) X] [FiniteDimensional ℚ X] :
    finrank ℚ (S × K →ₗ[(MonoidAlgebra ℚ G)] X) = finrank ℚ (S →ₗ[(MonoidAlgebra ℚ G)] X) + finrank ℚ (K →ₗ[(MonoidAlgebra ℚ G)] X) := by
  have := fd_hom G S X
  have := fd_hom G K X
  rw [← (LinearMap.coprodEquiv (R := (MonoidAlgebra ℚ G)) (M := S) (M₂ := K) (M₃ := X) ℚ).finrank_eq,
    Module.finrank_prod]

/-- same Hom dimensions into every finite-dimensional module of universe `c` -/
def HomEq (M : Type a) (N : Type b) [AddCommGroup M] [Module (MonoidAlgebra ℚ G) M]
    [AddCommGroup N] [Module (MonoidAlgebra ℚ G) N] : Prop :=
  ∀ (X : Type c) [AddCommGroup X] [Module ℚ X] [Module (MonoidAlgebra ℚ G) X] [IsScalarTower ℚ (MonoidAlgebra ℚ G) X]
    [FiniteDimensional ℚ X], finrank ℚ (M →ₗ[(MonoidAlgebra ℚ G)] X) = finrank ℚ (N →ₗ[(MonoidAlgebra ℚ G)] X)

theorem split_of_surj (M : Type a) (S : Type b) [AddCommGroup M] [Module (MonoidAlgebra ℚ G) M]
    [AddCommGroup S] [Module (MonoidAlgebra ℚ G) S] (φ : M →ₗ[(MonoidAlgebra ℚ G)] S) (hφ : Function.Surjective φ) :
    Nonempty (M ≃ₗ[(MonoidAlgebra ℚ G)] S × LinearMap.ker φ) := by
  obtain ⟨C, hC⟩ := exists_isCompl (LinearMap.ker φ)
  have e1 : C ≃ₗ[(MonoidAlgebra ℚ G)] S :=
    (Submodule.quotientEquivOfIsCompl (LinearMap.ker φ) C hC).symm.trans
      (φ.quotKerEquivOfSurjective hφ)
  exact ⟨(Submodule.prodEquivOfIsCompl C (LinearMap.ker φ) hC.symm).symm.trans
    (e1.prodCongr (LinearEquiv.refl _ _))⟩

theorem proj_ne_zero (N : Type b) [AddCommGroup N] [Module (MonoidAlgebra ℚ G) N] (S N' : Submodule (MonoidAlgebra ℚ G) N)
    [Nontrivial S] (h : IsCompl S N') : Submodule.projectionOnto S N' h ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  apply hx
  have := Submodule.projectionOnto_apply_left h x
  rw [h0] at this
  exact this.symm


theorem homeq_sub (M : Type a) (N : Type b) [AddCommGroup M] [Module ℚ M] [Module (MonoidAlgebra ℚ G) M]
    [IsScalarTower ℚ (MonoidAlgebra ℚ G) M] [FiniteDimensional ℚ M]
    [AddCommGroup N] [Module ℚ N] [Module (MonoidAlgebra ℚ G) N] [IsScalarTower ℚ (MonoidAlgebra ℚ G) N] [FiniteDimensional ℚ N]
    (S : Type*) (S' : Type*) [AddCommGroup S] [Module ℚ S] [Module (MonoidAlgebra ℚ G) S]
    [IsScalarTower ℚ (MonoidAlgebra ℚ G) S] [FiniteDimensional ℚ S]
    [AddCommGroup S'] [Module ℚ S'] [Module (MonoidAlgebra ℚ G) S'] [IsScalarTower ℚ (MonoidAlgebra ℚ G) S'] [FiniteDimensional ℚ S']
    (K : Type a) (K' : Type b) [AddCommGroup K] [Module ℚ K] [Module (MonoidAlgebra ℚ G) K]
    [IsScalarTower ℚ (MonoidAlgebra ℚ G) K] [FiniteDimensional ℚ K]
    [AddCommGroup K'] [Module ℚ K'] [Module (MonoidAlgebra ℚ G) K'] [IsScalarTower ℚ (MonoidAlgebra ℚ G) K'] [FiniteDimensional ℚ K']
    (eM : M ≃ₗ[(MonoidAlgebra ℚ G)] S × K) (eN : N ≃ₗ[(MonoidAlgebra ℚ G)] S' × K') (eS : S ≃ₗ[(MonoidAlgebra ℚ G)] S')
    (h : HomEq.{u, a, b, c} G M N) : HomEq.{u, a, b, c} G K K' := by
  intro X _ _ _ _ _
  have h1 := h X
  rw [hom_equiv G M (S × K) X eM, hom_equiv G N (S' × K') X eN, hom_prod G, hom_prod G,
    hom_equiv G S S' X eS] at h1
  omega

theorem classify : ∀ (d : ℕ) (N : Type b) [AddCommGroup N] [Module ℚ N] [Module (MonoidAlgebra ℚ G) N]
    [IsScalarTower ℚ (MonoidAlgebra ℚ G) N] [FiniteDimensional ℚ N], finrank ℚ N = d →
    ∀ (M : Type a) [AddCommGroup M] [Module ℚ M] [Module (MonoidAlgebra ℚ G) M]
    [IsScalarTower ℚ (MonoidAlgebra ℚ G) M] [FiniteDimensional ℚ M],
    HomEq.{u, a, b, a} G M N → HomEq.{u, a, b, b} G M N → Nonempty (M ≃ₗ[(MonoidAlgebra ℚ G)] N) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro N _ _ _ _ _ hd M _ _ _ _ _ hA hB
  by_cases hN : Nontrivial N
  · obtain ⟨S, hS⟩ := IsSemisimpleModule.exists_simple_submodule (MonoidAlgebra ℚ G) N
    obtain ⟨N', hc⟩ := exists_isCompl S
    have := fd_sub G N S
    have := fd_sub G N N'
    have : Nontrivial S := IsSimpleModule.nontrivial (MonoidAlgebra ℚ G) S
    have hpr := proj_ne_zero G N S N' hc
    have := fd_hom G N S
    have := fd_hom G M S
    have hpos : 0 < finrank ℚ (N →ₗ[(MonoidAlgebra ℚ G)] S) := by
      have : Nontrivial (N →ₗ[(MonoidAlgebra ℚ G)] S) := ⟨⟨_, 0, hpr⟩⟩
      exact Module.finrank_pos (R := ℚ) (M := N →ₗ[(MonoidAlgebra ℚ G)] S)
    rw [← hB S] at hpos
    have : Nontrivial (M →ₗ[(MonoidAlgebra ℚ G)] S) := (Module.finrank_pos_iff (R := ℚ) (M := M →ₗ[(MonoidAlgebra ℚ G)] S)).mp hpos
    obtain ⟨φ, hφ⟩ := exists_ne (0 : M →ₗ[(MonoidAlgebra ℚ G)] S)
    have hsurj : Function.Surjective φ := (LinearMap.surjective_or_eq_zero φ).resolve_right hφ
    obtain ⟨eM⟩ := split_of_surj G M S φ hsurj
    have := fd_sub G M (LinearMap.ker φ)
    let eN : N ≃ₗ[(MonoidAlgebra ℚ G)] S × N' := (Submodule.prodEquivOfIsCompl S N' hc).symm
    have hdim : finrank ℚ N' < d := by
      rw [← hd, (eN.restrictScalars ℚ).finrank_eq, Module.finrank_prod]
      have : 0 < finrank ℚ S := Module.finrank_pos
      omega
    obtain ⟨e⟩ := ih (finrank ℚ N') hdim N' rfl (LinearMap.ker φ)
      (homeq_sub G M N S S (LinearMap.ker φ) N' eM eN (LinearEquiv.refl _ _) hA)
      (homeq_sub G M N S S (LinearMap.ker φ) N' eM eN (LinearEquiv.refl _ _) hB)
    exact ⟨eM.trans (((LinearEquiv.refl (MonoidAlgebra ℚ G) S).prodCongr e).trans eN.symm)⟩
  · rw [not_nontrivial_iff_subsingleton] at hN
    by_cases hM : Nontrivial M
    · exfalso
      obtain ⟨S, hS⟩ := IsSemisimpleModule.exists_simple_submodule (MonoidAlgebra ℚ G) M
      obtain ⟨M', hc⟩ := exists_isCompl S
      have := fd_sub G M S
      have : Nontrivial S := IsSimpleModule.nontrivial (MonoidAlgebra ℚ G) S
      have hpr := proj_ne_zero G M S M' hc
      have := fd_hom G M S
      have hpos : 0 < finrank ℚ (M →ₗ[(MonoidAlgebra ℚ G)] S) := by
        have : Nontrivial (M →ₗ[(MonoidAlgebra ℚ G)] S) := ⟨⟨_, 0, hpr⟩⟩
        exact Module.finrank_pos (R := ℚ) (M := M →ₗ[(MonoidAlgebra ℚ G)] S)
      rw [hA S] at hpos
      have : Subsingleton (N →ₗ[(MonoidAlgebra ℚ G)] S) := ⟨fun f g => LinearMap.ext fun x => by
        rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
      rw [Module.finrank_zero_of_subsingleton] at hpos
      exact lt_irrefl 0 hpos
    · rw [not_nontrivial_iff_subsingleton] at hM
      exact ⟨LinearEquiv.ofSubsingleton M N⟩

end SwanCL



open Module
open scoped TensorProduct

namespace SwanP3

universe u v

section Chi
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]
variable (X : Type*) [AddCommGroup X] [Module ℚ X] [Module (MonoidAlgebra ℚ G) X]
  [IsScalarTower ℚ (MonoidAlgebra ℚ G) X] [FiniteDimensional ℚ X]

noncomputable def chi (h : G) : ℚ :=
  LinearMap.trace ℚ X (Algebra.lsmul ℚ ℚ X (MonoidAlgebra.single h (1 : ℚ)))

theorem trace_lsmul (a : MonoidAlgebra ℚ G) :
    LinearMap.trace ℚ X (Algebra.lsmul ℚ ℚ X a) = ∑ h, a.coeff h * chi X h := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
  | single m r =>
    have : MonoidAlgebra.single m r = r • MonoidAlgebra.single m (1 : ℚ) := by
      rw [MonoidAlgebra.smul_single', mul_one]
    rw [this, map_smul, map_smul]
    simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single m]
    · simp [chi]
    · intro b _ hb; simp [Ne.symm hb]
    · simp

theorem chi_conj (c h : G) : chi X (c * h * c⁻¹) = chi X h := by
  have h1 : MonoidAlgebra.single (c * h * c⁻¹) (1 : ℚ) =
      MonoidAlgebra.single c 1 * MonoidAlgebra.single h 1 * MonoidAlgebra.single c⁻¹ 1 := by
    simp [MonoidAlgebra.single_mul_single]
  have h2 : MonoidAlgebra.single c⁻¹ (1 : ℚ) * MonoidAlgebra.single c 1 = 1 := by
    simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]
  simp only [chi]
  have hm : ∀ x y : MonoidAlgebra ℚ G, Algebra.lsmul ℚ ℚ X (x * y) =
      Algebra.lsmul ℚ ℚ X x * Algebra.lsmul ℚ ℚ X y := fun x y => map_mul _ x y
  have h1' : Algebra.lsmul ℚ ℚ X (1 : MonoidAlgebra ℚ G) = 1 := map_one _
  rw [h1, hm, hm, LinearMap.trace_mul_comm, ← mul_assoc, ← hm, h2, h1', one_mul]

theorem chi_one : chi X (1 : G) = finrank ℚ X := by
  simp only [chi]
  have h1' : Algebra.lsmul ℚ ℚ X (1 : MonoidAlgebra ℚ G) = 1 := map_one _
  rw [← MonoidAlgebra.one_def, h1', LinearMap.trace_one]

open Classical in
theorem sum_class (τ : G → ℚ)
    (hτ : ∀ g : G, g ≠ 1 → ∑ h ∈ Finset.univ.filter (fun h => IsConj h g), τ h = 0) :
    ∑ h, τ h * chi X h = τ 1 * finrank ℚ X := by
  rw [← Finset.sum_fiberwise Finset.univ (fun h => ConjClasses.mk h)]
  rw [Finset.sum_eq_single (ConjClasses.mk 1)]
  · have : Finset.univ.filter (fun h : G => ConjClasses.mk h = ConjClasses.mk 1) = {1} := by
      ext h
      simp [ConjClasses.mk_eq_mk_iff_isConj, isConj_one_right]
    rw [this, Finset.sum_singleton, chi_one]
  · intro c _ hc
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
    have hg : g ≠ 1 := fun h => hc (by rw [h])
    have hf : Finset.univ.filter (fun h : G => ConjClasses.mk h = ConjClasses.mk g) =
        Finset.univ.filter (fun h => IsConj h g) := by
      ext h
      simp [ConjClasses.mk_eq_mk_iff_isConj]
    rw [hf]
    have : ∀ h ∈ Finset.univ.filter (fun h => IsConj h g), τ h * chi X h = τ h * chi X g := by
      intro h hh
      simp only [Finset.mem_filter] at hh
      obtain ⟨c, hc⟩ := isConj_iff.mp hh.2
      rw [← hc, chi_conj]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hτ g hg, zero_mul]
  · simp

end Chi

end SwanP3



open Module
open scoped TensorProduct



namespace SwanR

/-- The rational representation in the form used below; `rational_eq` shows it is the
statement's `rationalRep`. -/
noncomputable def ratRep (G : Type*) [Group G] (P : Type*) [AddCommGroup P]
    [Module (MonoidAlgebra ℤ G) P] : Representation ℚ G (ℚ ⊗[ℤ] P) where
  toFun g := (DistribSMul.toLinearMap ℤ P (MonoidAlgebra.of ℤ G g)).baseChange ℚ
  map_one' := by
    rw [map_one]
    ext p
    simp
  map_mul' g h := by
    ext p
    simp [← mul_smul, MonoidAlgebra.single_mul_single]

theorem rational_eq (G : Type*) [Group G] (P : Type*) [AddCommGroup P]
    [Module (MonoidAlgebra ℤ G) P] : OMA.S_mo_237783.rationalRep G P = ratRep G P := by
  ext g p
  simp [OMA.S_mo_237783.rationalRep, ratRep]

end SwanR

open SwanR

namespace SwanP4

open OMA.S_mo_237783

universe u v

variable {G : Type u} [Group G] {P : Type v} [AddCommGroup P] [Module (MonoidAlgebra ℤ G) P]

noncomputable abbrev ι (G : Type u) [Group G] : MonoidAlgebra ℤ G →+* MonoidAlgebra ℚ G :=
  MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ)

/-- identity map into the type synonym -/
noncomputable def toV (G : Type u) [Group G] (P : Type v) [AddCommGroup P] [Module (MonoidAlgebra ℤ G) P]
    (x : ℚ ⊗[ℤ] P) : (ratRep G P).asModule := (ratRep G P).asModuleEquiv.symm x

theorem ratRep_tmul (g : G) (q : ℚ) (p : P) :
    ratRep G P g (q ⊗ₜ p) = q ⊗ₜ (MonoidAlgebra.single g (1 : ℤ) • p) := by
  simp [ratRep]

theorem toV_add (x y : ℚ ⊗[ℤ] P) : toV G P (x + y) = toV G P x + toV G P y := map_add _ _ _

theorem toV_zero : toV G P 0 = 0 := map_zero _

theorem toV_smul (q : ℚ) (x : ℚ ⊗[ℤ] P) : toV G P (q • x) = q • toV G P x := map_smul _ _ _

theorem toV_zsmul (q : ℤ) (x : ℚ ⊗[ℤ] P) : toV G P (q • x) = q • toV G P x := map_zsmul _ _ _

theorem single_smul_toV (g : G) (r : ℚ) (x : ℚ ⊗[ℤ] P) :
    MonoidAlgebra.single g r • toV G P x = toV G P (r • ratRep G P g x) := by
  rw [Representation.single_smul]
  simp [toV]
  rfl

theorem smul_toV_one (x : MonoidAlgebra ℤ G) (y : P) :
    (ι G x) • toV G P ((1 : ℚ) ⊗ₜ[ℤ] y) = toV G P ((1 : ℚ) ⊗ₜ (x • y)) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, zero_smul, zero_smul, TensorProduct.tmul_zero, toV_zero]
  | add x z hx hz =>
    rw [map_add, add_smul, hx, hz, add_smul, TensorProduct.tmul_add, toV_add]
  | single g r =>
    rw [ι, MonoidAlgebra.mapRingHom_single, single_smul_toV, ratRep_tmul]
    congr 1
    have h1 : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : ℤ) := by
      rw [MonoidAlgebra.smul_single', mul_one]
    rw [h1, smul_assoc, TensorProduct.smul_tmul',
      (TensorProduct.smul_tmul r (1 : ℚ) (MonoidAlgebra.single g (1 : ℤ) • y)).symm]
    congr 1

variable {n : ℕ}

/-- the additive map `p ↦ (ι (s p j))_j` -/
noncomputable def Lmap (s : P →ₗ[MonoidAlgebra ℤ G] (Fin n → MonoidAlgebra ℤ G)) :
    P →ₗ[ℤ] (Fin n → MonoidAlgebra ℚ G) where
  toFun p j := ι G (s p j)
  map_add' p q := by funext j; simp
  map_smul' r p := by funext j; simp

noncomputable def α0 (s : P →ₗ[MonoidAlgebra ℤ G] (Fin n → MonoidAlgebra ℤ G)) :
    ℚ ⊗[ℤ] P →ₗ[ℚ] (Fin n → MonoidAlgebra ℚ G) :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton ℚ _ (Lmap s))

theorem α0_tmul (s : P →ₗ[MonoidAlgebra ℤ G] (Fin n → MonoidAlgebra ℤ G)) (q : ℚ) (p : P) :
    α0 s (q ⊗ₜ p) = q • Lmap s p := by
  simp [α0]

theorem α0_rho (s : P →ₗ[MonoidAlgebra ℤ G] (Fin n → MonoidAlgebra ℤ G)) (g : G)
    (x : ℚ ⊗[ℤ] P) :
    α0 s (ratRep G P g x) = MonoidAlgebra.single g (1 : ℚ) • α0 s x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul q p =>
    rw [ratRep_tmul, α0_tmul, α0_tmul]
    funext j
    simp only [Lmap, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, map_smul, smul_eq_mul,
      map_mul, ι, MonoidAlgebra.mapRingHom_single, map_one]
    rw [mul_smul_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]

theorem α0_alg (s : P →ₗ[MonoidAlgebra ℤ G] (Fin n → MonoidAlgebra ℤ G))
    (a : MonoidAlgebra ℚ G) (x : ℚ ⊗[ℤ] P) :
    α0 s ((ratRep G P).asAlgebraHom a x) = a • α0 s x := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb, add_smul]
  | single g r =>
    rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, map_smul, α0_rho]
    have h1 : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : ℚ) := by
      rw [MonoidAlgebra.smul_single', mul_one]
    rw [h1, smul_assoc]

noncomputable def αmap (s : P →ₗ[MonoidAlgebra ℤ G] (Fin n → MonoidAlgebra ℤ G)) :
    (ratRep G P).asModule →ₗ[MonoidAlgebra ℚ G] (Fin n → MonoidAlgebra ℚ G) where
  toFun v := α0 s ((ratRep G P).asModuleEquiv v)
  map_add' v w := by rw [map_add, map_add]
  map_smul' a v := by
    rw [Representation.asModuleEquiv_map_smul, α0_alg]
    rfl

theorem αmap_toV (s : P →ₗ[MonoidAlgebra ℤ G] (Fin n → MonoidAlgebra ℤ G)) (x : ℚ ⊗[ℤ] P) :
    αmap s (toV G P x) = α0 s x := by
  simp [αmap, toV]

noncomputable def βmap (π : (Fin n → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] P) :
    (Fin n → MonoidAlgebra ℚ G) →ₗ[MonoidAlgebra ℚ G] (ratRep G P).asModule :=
  Fintype.linearCombination (MonoidAlgebra ℚ G)
    (fun i => toV G P ((1 : ℚ) ⊗ₜ π (Pi.single i 1)))

theorem sum_single_eq' {R : Type*} [Ring R] (x : Fin n → R) :
    ∑ j, x j • (Pi.single j 1 : Fin n → R) = x := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem βα (s : P →ₗ[MonoidAlgebra ℤ G] (Fin n → MonoidAlgebra ℤ G))
    (π : (Fin n → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] P) (hs : π ∘ₗ s = LinearMap.id) :
    βmap π ∘ₗ αmap s = LinearMap.id := by
  apply LinearMap.ext
  intro v
  rw [← (ratRep G P).asModuleEquiv.symm_apply_apply v]
  generalize (ratRep G P).asModuleEquiv v = x
  show βmap π (αmap s (toV G P x)) = toV G P x
  rw [αmap_toV]
  induction x using TensorProduct.induction_on with
  | zero => simp [toV_zero]
  | tmul q p =>
    rw [α0_tmul, LinearMap.map_smul_of_tower]
    have : βmap π (Lmap s p) = toV G P ((1 : ℚ) ⊗ₜ p) := by
      simp only [βmap, Fintype.linearCombination_apply, Lmap, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [smul_toV_one]
      have hp : ∑ j, s p j • π (Pi.single j 1) = p := by
        simp_rw [← map_smul, ← map_sum]
        rw [sum_single_eq']
        exact LinearMap.congr_fun hs p
      simp only [toV]
      rw [← map_sum, ← TensorProduct.tmul_sum, hp]
    rw [this, ← toV_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy, toV_add]

end SwanP4

namespace SwanFIN

open OMA.S_mo_237783 SwanP4

universe u v w

variable {G : Type u} [Group G] {P : Type v} [AddCommGroup P] [Module (MonoidAlgebra ℤ G) P]
variable {n : ℕ}

/-- the coefficient matrices of the idempotent `s ∘ π` -/
noncomputable def Amat (s : P →ₗ[MonoidAlgebra ℤ G] (Fin n → MonoidAlgebra ℤ G))
    (π : (Fin n → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] P) (h : G) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (s (π (Pi.single i 1)) j).coeff h

theorem Mmat_idem (s : P →ₗ[MonoidAlgebra ℤ G] (Fin n → MonoidAlgebra ℤ G))
    (π : (Fin n → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] P) (hs : π ∘ₗ s = LinearMap.id)
    (i k : Fin n) :
    ∑ j, s (π (Pi.single i 1)) j * s (π (Pi.single j 1)) k = s (π (Pi.single i 1)) k := by
  have hE : ∀ x : Fin n → MonoidAlgebra ℤ G, s (π x) = ∑ j, x j • s (π (Pi.single j 1)) := by
    intro x
    conv_lhs => rw [← sum_single_eq' x]
    simp [map_sum, map_smul]
  have h2 : s (π (s (π (Pi.single i 1)))) = s (π (Pi.single i 1)) := by
    rw [show π (s (π (Pi.single i 1))) = π (Pi.single i 1) from
      LinearMap.congr_fun hs (π (Pi.single i 1))]
  have h3 := congrFun (hE (s (π (Pi.single i 1)))) k
  rw [h2] at h3
  rw [h3]
  simp [Finset.sum_apply]

theorem hA_of (s : P →ₗ[MonoidAlgebra ℤ G] (Fin n → MonoidAlgebra ℤ G))
    (π : (Fin n → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] P) (hs : π ∘ₗ s = LinearMap.id)
    [Fintype G] (g : G) :
    ∑ h, Amat s π h * Amat s π (h⁻¹ * g) = Amat s π g := by
  ext i k
  simp only [Matrix.sum_apply, Matrix.mul_apply, Amat]
  rw [Finset.sum_comm]
  rw [← Mmat_idem s π hs i k, MonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
  intro h
  simp

theorem αβ_single (s : P →ₗ[MonoidAlgebra ℤ G] (Fin n → MonoidAlgebra ℤ G))
    (π : (Fin n → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] P) (i j : Fin n) :
    αmap s (βmap π (Pi.single i 1)) j = ι G (s (π (Pi.single i 1)) j) := by
  simp only [βmap, Fintype.linearCombination_apply_single, one_smul, αmap_toV, α0_tmul]
  simp [Lmap]

theorem key_formula [Fintype G] [DecidableEq G]
    (s : P →ₗ[MonoidAlgebra ℤ G] (Fin n → MonoidAlgebra ℤ G))
    (π : (Fin n → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] P) (hs : π ∘ₗ s = LinearMap.id)
    (X : Type w) [AddCommGroup X] [Module ℚ X] [Module (MonoidAlgebra ℚ G) X]
    [IsScalarTower ℚ (MonoidAlgebra ℚ G) X] [FiniteDimensional ℚ X] :
    (Module.finrank ℚ ((ratRep G P).asModule →ₗ[MonoidAlgebra ℚ G] X) : ℚ) =
      ((Amat s π 1).trace : ℚ) * Module.finrank ℚ X := by
  rw [SwanHM.finrank_hom (αmap s) (βmap π) (βα s π hs)]
  simp_rw [αβ_single, SwanP3.trace_lsmul, MonoidAlgebra.coeff_mapRingHom]
  rw [Finset.sum_comm]
  have : ∀ h : G, ∑ i, (((Int.castRingHom ℚ) ((s (π (Pi.single i 1)) i).coeff h)) * SwanP3.chi X h)
      = ((Amat s π h).trace : ℚ) * SwanP3.chi X h := by
    intro h
    rw [← Finset.sum_mul]
    simp [Matrix.trace, Amat]
  simp_rw [this]
  apply SwanP3.sum_class X
  intro g hg
  have := SwanNK.necklace (Amat s π) (hA_of s π hs) g hg
  rw [← Int.cast_sum]
  exact_mod_cast this


theorem free_formula (G : Type u) [Group G] [Fintype G] (r : ℕ)
    (X : Type w) [AddCommGroup X] [Module ℚ X] [Module (MonoidAlgebra ℚ G) X]
    [IsScalarTower ℚ (MonoidAlgebra ℚ G) X] [FiniteDimensional ℚ X] :
    (Module.finrank ℚ ((Fin r → MonoidAlgebra ℚ G) →ₗ[MonoidAlgebra ℚ G] X) : ℚ) =
      (r : ℚ) * Module.finrank ℚ X := by
  rw [SwanHM.finrank_hom (LinearMap.id) (LinearMap.id) (LinearMap.id_comp _)]
  simp only [LinearMap.id_apply, Pi.single_eq_same]
  have h1' : Algebra.lsmul ℚ ℚ X (1 : MonoidAlgebra ℚ G) = 1 := map_one _
  simp [h1', LinearMap.trace_one]

theorem final (G : Type u) [Group G] [Finite G] (P : Type v) [AddCommGroup P]
    [Module (MonoidAlgebra ℤ G) P] [Module.Finite (MonoidAlgebra ℤ G) P]
    [Module.Projective (MonoidAlgebra ℤ G) P] :
    Module.Free (MonoidAlgebra ℚ G) (ratRep G P).asModule := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' (MonoidAlgebra ℤ G) P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hβα := βα s π hs
  have hβsurj : Function.Surjective (βmap π) := fun v =>
    ⟨αmap s v, LinearMap.congr_fun hβα v⟩
  have hVfin : FiniteDimensional ℚ (ratRep G P).asModule :=
    Module.Finite.of_surjective ((βmap π).restrictScalars ℚ) hβsurj
  set t : ℤ := (Amat s π 1).trace with ht
  have hAfin : FiniteDimensional ℚ (MonoidAlgebra ℚ G) := inferInstance
  have ht0 : 0 ≤ t := by
    have h1 := key_formula s π hs (MonoidAlgebra ℚ G)
    have h2 : 0 < Module.finrank ℚ (MonoidAlgebra ℚ G) := Module.finrank_pos
    by_contra hneg
    have h3 : (t : ℚ) < 0 := by exact_mod_cast (not_le.mp hneg)
    have h4 : (t : ℚ) * Module.finrank ℚ (MonoidAlgebra ℚ G) < 0 :=
      mul_neg_of_neg_of_pos h3 (by exact_mod_cast h2)
    rw [← ht] at h1
    rw [← h1] at h4
    exact absurd h4 (not_lt.mpr (Nat.cast_nonneg _))
  set r : ℕ := t.toNat with hr
  have hrt : (r : ℚ) = (t : ℚ) := by
    rw [hr]
    exact_mod_cast Int.toNat_of_nonneg ht0
  have hA : SwanCL.HomEq.{u, v, u, v} G (ratRep G P).asModule (Fin r → MonoidAlgebra ℚ G) := by
    intro X _ _ _ _ _
    have h1 := key_formula s π hs X
    have h2 := free_formula G r X
    rw [← ht, ← hrt, ← h2] at h1
    exact_mod_cast h1
  have hB : SwanCL.HomEq.{u, v, u, u} G (ratRep G P).asModule (Fin r → MonoidAlgebra ℚ G) := by
    intro X _ _ _ _ _
    have h1 := key_formula s π hs X
    have h2 := free_formula G r X
    rw [← ht, ← hrt, ← h2] at h1
    exact_mod_cast h1
  obtain ⟨e⟩ := SwanCL.classify G _ (Fin r → MonoidAlgebra ℚ G) rfl (ratRep G P).asModule hA hB
  exact Module.Free.of_equiv e.symm

end SwanFIN


theorem OMA.solution : type_of% @OMA.S_mo_237783.main := by
  intro G _ _ P _ _ _ _
  rw [SwanR.rational_eq]
  exact SwanFIN.final G P
