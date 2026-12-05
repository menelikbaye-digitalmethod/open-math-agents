import OMAStatements.S_mo_243593
import Mathlib

open scoped TensorProduct
open PiTensorProduct Finset
open OMA.S_mo_243593

universe u v

namespace OMA.P_mo_243593

variable {k : Type u} {A : Type v} [CommRing k] [Ring A] [Algebra k A]

/-- The face map on a pure tensor. -/
theorem face_tprod (n : ℕ) (i : Fin (n + 2)) (a : Fin (n + 2) → A) :
    face k A n i (PiTensorProduct.tprod k a) = PiTensorProduct.tprod k (faceFun n i a) := by
  unfold face
  rw [PiTensorProduct.lift.tprod]
  rfl

/-- The conjugation map on a pure tensor. -/
theorem conjMap_tprod (u : Aˣ) (n : ℕ) (a : Fin (n + 1) → A) :
    conjMap k u n (PiTensorProduct.tprod k a) = PiTensorProduct.tprod k (fun j => (u : A) * (a j * ((u⁻¹ : Aˣ) : A))) := by
  unfold conjMap
  rw [PiTensorProduct.map_tprod]
  rfl

/-- Restriction of a sequence to a tuple of length `N + 1`. -/
def res (N : ℕ) (s : ℕ → A) : Fin (N + 1) → A := fun x => s x

/-- Extension of a tuple to a sequence by zero. -/
def ext0 {N : ℕ} (a : Fin (N + 1) → A) : ℕ → A := fun m => if h : m < N + 1 then a ⟨m, h⟩ else 0

/-- Restricting the extension gives the tuple back. -/
theorem res_ext0 {N : ℕ} (a : Fin (N + 1) → A) : res N (ext0 a) = a := by
  funext x
  have hx := x.isLt
  simp only [res, ext0]
  rw [dif_pos hx]

/-- Restrictions agree when the sequences agree on the initial segment. -/
theorem res_congr (N : ℕ) (t t' : ℕ → A) (h : ∀ l, l ≤ N → t l = t' l) : res N t = res N t' := by
  funext x
  exact h x (by have := x.isLt; omega)

/-- The Hochschild faces on sequences. -/
def fs (N i : ℕ) (s : ℕ → A) : ℕ → A := fun j =>
  if i = N + 1 then (if j = 0 then s (N + 1) * s 0 else s j)
  else if j < i then s j
  else if j = i then s j * s (j + 1)
  else s (j + 1)

/-- `faceFun` is `fs` on restrictions. -/
theorem faceFun_res (N : ℕ) (i : Fin (N + 2)) (s : ℕ → A) :
    faceFun N i (res (N + 1) s) = res N (fs N i s) := by
  funext j
  simp only [faceFun, res, fs, Fin.val_last, Fin.val_zero, Fin.val_castSucc, Fin.val_succ]

/-- The presimplicial homotopy on sequences. -/
def hs (u : Aˣ) (j : ℕ) (s : ℕ → A) : ℕ → A := fun l =>
  if l = 0 then s 0 * ((u⁻¹ : Aˣ) : A)
  else if l ≤ j then (u : A) * s l * ((u⁻¹ : Aˣ) : A)
  else if l = j + 1 then (u : A)
  else s (l - 1)

/-- The coordinatewise linear maps used by the homotopy. -/
def phi (k : Type u) {A : Type v} [CommRing k] [Ring A] [Algebra k A] (u : Aˣ) (j m : ℕ) : A →ₗ[k] A :=
  if m = 0 then LinearMap.mulRight k ((u⁻¹ : Aˣ) : A)
  else if m ≤ j then (LinearMap.mulLeft k (u : A)).comp (LinearMap.mulRight k ((u⁻¹ : Aˣ) : A))
  else LinearMap.id

/-- The insertion position of the homotopy. -/
def pos (N j : ℕ) : Fin (N + 2) := ⟨min (j + 1) (N + 1), by omega⟩

/-- The homotopy `h_j` as a multilinear map. -/
def hML (k : Type u) {A : Type v} [CommRing k] [Ring A] [Algebra k A] (u : Aˣ) (N j : ℕ) :
    MultilinearMap k (fun _ : Fin (N + 1) => A) (HC k A (N + 1)) :=
  (((PiTensorProduct.tprod k : MultilinearMap k (fun _ : Fin (N + 2) => A) (HC k A (N + 1))).curryMid (pos N j)
    (u : A)).compLinearMap (fun m : Fin (N + 1) => phi k u j m) :)

/-- The homotopy `h_j` on restricted sequences. -/
theorem hML_res (u : Aˣ) (N j : ℕ) (hj : j ≤ N) (s : ℕ → A) :
    hML k u N j (res N s) = PiTensorProduct.tprod k (res (N + 1) (hs u j s)) := by
  have h1 : hML k u N j (res N s) =
      PiTensorProduct.tprod k ((pos N j).insertNth (u : A) (fun m : Fin (N + 1) => phi k u j m (res N s m))) := rfl
  rw [h1]
  congr 1
  rw [Fin.insertNth_eq_iff]
  have hp : ((pos N j : Fin (N + 2)) : ℕ) = j + 1 := by
    simp only [pos]
    omega
  constructor
  · simp [res, hs, hp]
  · funext m
    have hm := m.isLt
    simp only [Fin.removeNth, res, hs, phi, Fin.succAbove, Fin.lt_def, hp, Fin.val_castSucc]
    by_cases h2 : (m : ℕ) < j + 1
    · rw [if_pos h2]
      simp only [Fin.val_castSucc]
      by_cases h3 : (m : ℕ) = 0
      · simp [h3]
      · rw [if_neg h3, if_pos (by omega), if_neg h3, if_pos (by omega)]
        simp [mul_assoc]
    · rw [if_neg h2]
      simp only [Fin.val_succ]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      simp

/-- The chain homotopy `h = ∑ (-1)^j h_j`. -/
def Hlin (k : Type u) {A : Type v} [CommRing k] [Ring A] [Algebra k A] (u : Aˣ) (N : ℕ) :
    HC k A N →ₗ[k] HC k A (N + 1) :=
  ∑ j ∈ range (N + 1), (-1 : k) ^ j • PiTensorProduct.lift (hML k u N j)

/-- The homotopy on a pure tensor. -/
theorem Hlin_tprod (u : Aˣ) (N : ℕ) (s : ℕ → A) :
    Hlin k u N (PiTensorProduct.tprod k (res N s)) =
      ∑ j ∈ range (N + 1), (-1 : k) ^ j • PiTensorProduct.tprod k (res (N + 1) (hs u j s)) := by
  simp only [Hlin, LinearMap.sum_apply, LinearMap.smul_apply, PiTensorProduct.lift.tprod]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [hML_res u N j (by have := Finset.mem_range.mp hj; omega)]

/-- The boundary on a pure tensor. -/
theorem bdry_tprod (N : ℕ) (s : ℕ → A) :
    bdry k A N (PiTensorProduct.tprod k (res (N + 1) s)) =
      ∑ i ∈ range (N + 2), (-1 : k) ^ i • PiTensorProduct.tprod k (res N (fs N i s)) := by
  simp only [bdry, LinearMap.sum_apply, LinearMap.smul_apply, face_tprod, faceFun_res]
  exact Fin.sum_univ_eq_sum_range (fun i => (-1 : k) ^ i • PiTensorProduct.tprod k (res N (fs N i s))) (N + 2)

/-- Signs square to one. -/
theorem sign_sq (j : ℕ) : (-1 : k) ^ j * (-1 : k) ^ j = 1 := by
  rw [← mul_pow]
  simp

/-- The combinatorial heart: a presimplicial homotopy gives a chain homotopy. -/
theorem sum_lemma {M : Type*} [AddCommGroup M] [Module k M] (N : ℕ) (P Q : ℕ → ℕ → M) (X Y : M)
    (h0 : P 0 0 = X) (hN : P (N + 1) N = Y)
    (hlt : ∀ i j, i < j → j ≤ N → P i j = Q (j - 1) i)
    (hd : ∀ j, j < N → P (j + 1) (j + 1) = P (j + 1) j)
    (hgt : ∀ i j, j + 1 < i → i ≤ N + 1 → P i j = Q j (i - 1)) :
    ∑ j ∈ range (N + 1), (-1 : k) ^ j • ∑ i ∈ range (N + 2), (-1 : k) ^ i • P i j +
      ∑ i ∈ range (N + 1), (-1 : k) ^ i • ∑ j ∈ range N, (-1 : k) ^ j • Q j i = X - Y := by
  let Af : ℕ → M := fun j => ∑ i ∈ range j, (-1 : k) ^ i • Q (j - 1) i
  let Bf : ℕ → M := fun j => ∑ i ∈ range (j + 1), (-1 : k) ^ i • Q j i
  let Df : ℕ → M := fun j => ∑ t ∈ range (N - j), (-1 : k) ^ (j + 1 + t) • Q j (j + 1 + t)
  have hP : ∀ j ∈ range (N + 1), ∑ i ∈ range (N + 2), (-1 : k) ^ i • P i j =
      Af j + ((-1 : k) ^ j • P j j - (-1 : k) ^ j • P (j + 1) j) - Df j := by
    intro j hj
    have hj' : j ≤ N := by have := Finset.mem_range.mp hj; omega
    have e1 : N + 2 = j + (2 + (N - j)) := by omega
    rw [e1, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one]
    have a1 : ∑ i ∈ range j, (-1 : k) ^ i • P i j = Af j := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [hlt i j (Finset.mem_range.mp hi) hj']
    have a2 : ∑ t ∈ range (N - j), (-1 : k) ^ (j + (2 + t)) • P (j + (2 + t)) j = - Df j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have ht' := Finset.mem_range.mp ht
      rw [hgt (j + (2 + t)) j (by omega) (by omega)]
      have e2 : j + (2 + t) - 1 = j + 1 + t := by omega
      have e3 : j + (2 + t) = (j + 1 + t) + 1 := by omega
      rw [e2, e3, pow_succ, mul_neg_one, neg_smul]
    rw [a1, a2]
    simp only [add_zero, pow_succ, mul_neg_one, neg_smul]
    abel
  have hQ : ∀ j ∈ range N, ∑ i ∈ range (N + 1), (-1 : k) ^ i • Q j i = Bf j + Df j := by
    intro j hj
    have hj' : j < N := Finset.mem_range.mp hj
    have e1 : N + 1 = (j + 1) + (N - j) := by omega
    rw [e1, Finset.sum_range_add]
  have s2 : ∑ i ∈ range (N + 1), (-1 : k) ^ i • ∑ j ∈ range N, (-1 : k) ^ j • Q j i =
      ∑ j ∈ range N, (-1 : k) ^ j • (Bf j + Df j) := by
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [← hQ j hj, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_comm]
  have s1 : ∑ j ∈ range (N + 1), (-1 : k) ^ j • ∑ i ∈ range (N + 2), (-1 : k) ^ i • P i j =
      ∑ j ∈ range (N + 1), (-1 : k) ^ j • Af j + ∑ j ∈ range (N + 1), (P j j - P (j + 1) j) -
        ∑ j ∈ range (N + 1), (-1 : k) ^ j • Df j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [hP j hj]
    simp only [smul_add, smul_sub, smul_smul, sign_sq, one_smul]
  have sA : ∑ j ∈ range (N + 1), (-1 : k) ^ j • Af j = - ∑ j ∈ range N, (-1 : k) ^ j • Bf j := by
    rw [Finset.sum_range_succ', ← Finset.sum_neg_distrib]
    have z : Af 0 = 0 := by simp [Af]
    rw [z, smul_zero, add_zero]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have : Af (j + 1) = Bf j := by simp [Af, Bf]
    rw [this, pow_succ, mul_neg_one, neg_smul]
  have sD : ∑ j ∈ range (N + 1), (-1 : k) ^ j • Df j = ∑ j ∈ range N, (-1 : k) ^ j • Df j := by
    rw [Finset.sum_range_succ]
    have z : Df N = 0 := by simp [Df]
    rw [z, smul_zero, add_zero]
  have sT : ∑ j ∈ range (N + 1), (P j j - P (j + 1) j) = X - Y := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.sum_range_succ (fun j => P (j + 1) j),
      h0, hN]
    have : ∑ j ∈ range N, P (j + 1) (j + 1) = ∑ j ∈ range N, P (j + 1) j :=
      Finset.sum_congr rfl (fun j hj => hd j (Finset.mem_range.mp hj))
    rw [this]
    abel
  rw [s1, s2, sA, sD, sT]
  simp only [smul_add, Finset.sum_add_distrib]
  abel

/-- Identity (I1), `d_0 h_0 = id`. -/
theorem I1 (u : Aˣ) (N : ℕ) (s : ℕ → A) : res N (fs N 0 (hs u 0 s)) = res N s :=
  res_congr _ _ _ (fun l hl => by
    simp only [fs, hs]
    repeat' (first | omega | contradiction | split)
    all_goals
      first
        | (subst_vars; simp [mul_assoc]; done)
        | (simp [*, mul_assoc]; done)
        | (congr 1; omega)
        | (congr 2; omega))

/-- Identity (I2), `d_{N+1} h_N` is conjugation. -/
theorem I2 (u : Aˣ) (N : ℕ) (s : ℕ → A) :
    res N (fs N (N + 1) (hs u N s)) = res N (fun m => (u : A) * (s m * ((u⁻¹ : Aˣ) : A))) :=
  res_congr _ _ _ (fun l hl => by
    simp only [fs, hs]
    repeat' (first | omega | contradiction | split)
    all_goals
      first
        | (subst_vars; simp [mul_assoc]; done)
        | (simp [*, mul_assoc]; done)
        | (congr 1; omega)
        | (congr 2; omega))

/-- Identity (I3), `d_i h_j = h_{j-1} d_i` for `i < j`. -/
theorem I3 (u : Aˣ) (M i j : ℕ) (hij : i < j) (hj : j ≤ M + 1) (s : ℕ → A) :
    res (M + 1) (fs (M + 1) i (hs u j s)) = res (M + 1) (hs u (j - 1) (fs M i s)) :=
  res_congr _ _ _ (fun l hl => by
    simp only [fs, hs]
    repeat' (first | omega | contradiction | split)
    all_goals
      first
        | (subst_vars; simp [mul_assoc]; done)
        | (simp [*, mul_assoc]; done)
        | (congr 1; omega)
        | (congr 2; omega))

/-- Identity (I4), `d_{j+1} h_{j+1} = d_{j+1} h_j`. -/
theorem I4 (u : Aˣ) (N j : ℕ) (hj : j < N) (s : ℕ → A) :
    res N (fs N (j + 1) (hs u (j + 1) s)) = res N (fs N (j + 1) (hs u j s)) :=
  res_congr _ _ _ (fun l hl => by
    simp only [fs, hs]
    repeat' (first | omega | contradiction | split)
    all_goals
      first
        | (subst_vars; simp [mul_assoc]; done)
        | (simp [*, mul_assoc]; done)
        | (congr 1; omega)
        | (congr 2; omega))

/-- Identity (I5), `d_i h_j = h_j d_{i-1}` for `i > j + 1`. -/
theorem I5 (u : Aˣ) (M i j : ℕ) (hij : j + 1 < i) (hi : i ≤ M + 2) (s : ℕ → A) :
    res (M + 1) (fs (M + 1) i (hs u j s)) = res (M + 1) (hs u j (fs M (i - 1) s)) :=
  res_congr _ _ _ (fun l hl => by
    simp only [fs, hs]
    repeat' (first | omega | contradiction | split)
    all_goals
      first
        | (subst_vars; simp [mul_assoc]; done)
        | (simp [*, mul_assoc]; done)
        | (congr 1; omega)
        | (congr 2; omega))

/-- The homotopy identity in degree zero. -/
theorem key_zero (u : Aˣ) (x : HC k A 0) :
    bdry k A 0 (Hlin k u 0 x) = x - conjMap k u 0 x := by
  have h : (bdry k A 0).comp (Hlin k u 0) = LinearMap.id - conjMap k u 0 := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
    obtain ⟨s, rfl⟩ : ∃ s : ℕ → A, a = res 0 s := ⟨ext0 a, (res_ext0 a).symm⟩
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, Hlin_tprod, map_sum, map_smul, bdry_tprod, conjMap_tprod]
    have e : (fun j : Fin (0 + 1) => (u : A) * (res 0 s j * ((u⁻¹ : Aˣ) : A))) =
        res 0 (fun m => (u : A) * (s m * ((u⁻¹ : Aˣ) : A))) := rfl
    rw [e, ← I1 u 0 s, ← I2 u 0 s]
    simp [Finset.sum_range_succ, sub_eq_add_neg]
  exact LinearMap.congr_fun h x

/-- The homotopy identity in positive degree. -/
theorem key_succ (u : Aˣ) (M : ℕ) (x : HC k A (M + 1)) :
    bdry k A (M + 1) (Hlin k u (M + 1) x) + Hlin k u M (bdry k A M x) =
      x - conjMap k u (M + 1) x := by
  have h : (bdry k A (M + 1)).comp (Hlin k u (M + 1)) + (Hlin k u M).comp (bdry k A M) =
      LinearMap.id - conjMap k u (M + 1) := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
    obtain ⟨s, rfl⟩ : ∃ s : ℕ → A, a = res (M + 1) s := ⟨ext0 a, (res_ext0 a).symm⟩
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.id_apply, Hlin_tprod, map_sum, map_smul, bdry_tprod,
      conjMap_tprod]
    have e : (fun j : Fin (M + 1 + 1) => (u : A) * (res (M + 1) s j * ((u⁻¹ : Aˣ) : A))) =
        res (M + 1) (fun m => (u : A) * (s m * ((u⁻¹ : Aˣ) : A))) := rfl
    rw [e]
    exact sum_lemma (k := k) (M + 1)
      (fun i j => PiTensorProduct.tprod k (res (M + 1) (fs (M + 1) i (hs u j s))))
      (fun j i => PiTensorProduct.tprod k (res (M + 1) (hs u j (fs M i s)))) _ _
      (by rw [I1]) (by rw [I2])
      (fun i j hij hj => by rw [I3 u M i j hij hj])
      (fun j hj => by rw [I4 u (M + 1) j hj])
      (fun i j hij hi => by rw [I5 u M i j hij hi])
  exact LinearMap.congr_fun h x

end OMA.P_mo_243593

theorem OMA.solution : type_of% @OMA.S_mo_243593.main := by
  intro k A _ _ _ u
  refine ⟨fun x => ⟨-(OMA.P_mo_243593.Hlin k u 0 x), ?_⟩, fun n x hx => ⟨-(OMA.P_mo_243593.Hlin k u (n + 1) x), ?_⟩⟩
  · rw [map_neg, OMA.P_mo_243593.key_zero]
    abel
  · have h := OMA.P_mo_243593.key_succ u n x
    rw [hx, map_zero, add_zero] at h
    rw [map_neg, h]
    abel
