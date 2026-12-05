import OMAStatements.S_arxiv_1808_00844
import Mathlib

namespace OMA.R_arxiv_1808_00844_R1

open OMA.S_arxiv_1808_00844

/-- The duplicated-endpoint identity at odd depth parameter. -/
def H1 : Prop :=
  ∀ k r : ℕ, 1 ≤ k → 1 ≤ r → Odd r → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P < p →
    wsum p k (seq10 r) = 0 ∧ wsumStar p k (seq10 r) = 0

/-- Only the integer grid from zero through the weight in each coordinate is needed. -/
def H2 : Prop :=
  ∀ k r : ℕ, 1 ≤ k → 1 ≤ r → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P < p →
    ∀ u v : Fin (k+1),
      wsum p k (seqA (u.val : ℚ) (v.val : ℚ) r) = wsum p k (seqB u.val v.val r) ∧
      wsumStar p k (seqA u.val v.val r) = wsumStar p k (seqB u.val v.val r)

lemma den_ok {p n : ℕ} (hn : 0 < n) (hp : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hn hp

lemma cast_mod {p : ℕ} [Fact p.Prime] (q : ℚ) : ratMod p q = (q : ZMod p) := by
  rw [ratMod, Rat.cast_def, div_eq_mul_inv]

lemma cast_seq {p r : ℕ} [Fact p.Prime] (a b : ℚ) (i : Fin (r+1))
    (ha : a.den < p) (hb : b.den < p) (hi : ((i.val : ℚ) * b).den < p) :
    ratMod p (seqA a b r i) = (a : ZMod p) + (i.val : ZMod p) * (b : ZMod p) ∧
    ratMod p (seqB a b r i) =
      (if i.val = 0 then (b : ZMod p) else (a : ZMod p) + (i.val : ZMod p) * (b : ZMod p)) := by
  have e : ratMod p (a + (i.val : ℚ) * b) =
      (a : ZMod p) + (i.val : ZMod p) * (b : ZMod p) := by
    rw [cast_mod, Rat.cast_add_of_ne_zero (den_ok a.den_pos ha) (den_ok (Rat.den_pos _) hi),
      Rat.cast_mul_of_ne_zero (by simp) (den_ok b.den_pos hb), Rat.cast_natCast]
  refine ⟨e, ?_⟩
  unfold seqB
  split_ifs <;> first | exact cast_mod _ | exact e

lemma nat_seq {p r : ℕ} [Fact p.Prime] (u v : ℕ) (i : Fin (r+1)) :
    ratMod p (seqA u v r i) = (u : ZMod p) + (i.val : ZMod p) * v ∧
    ratMod p (seqB u v r i) =
      (if i.val = 0 then (v : ZMod p) else (u : ZMod p) + (i.val : ZMod p) * v) := by
  have h : ratMod p ((u : ℚ) + (i.val : ℚ) * v) = (u : ZMod p) + (i.val : ZMod p) * v := by
    rw [← Nat.cast_mul, ← Nat.cast_add, cast_mod, Rat.cast_natCast, Nat.cast_add, Nat.cast_mul]
  refine ⟨h, ?_⟩
  unfold seqB
  split_ifs <;> first | exact h | simp [cast_mod]

lemma initial_zero (p k r : ℕ) :
    wsum p k (seqA 0 1 r) = 0 ∧ wsumStar p k (seqA 0 1 r) = 0 := by
  classical
  constructor <;> apply Finset.sum_eq_zero <;> intro ks hks <;> apply mul_eq_zero_of_left <;>
    apply Finset.prod_eq_zero (i := (0 : Fin (r+1))) (Finset.mem_univ _) <;>
    have hk := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hks).1) (0 : Fin (r+1)) <;>
    have hn := (Finset.mem_Icc.mp hk).1 <;>
    simp [seqA, ratMod, zero_pow (by omega : ks (0 : Fin (r+1)) ≠ 0)]
    

open Polynomial in
private theorem grid1808_line {p k : ℕ} (hp : p.Prime) (hk : k < p)
    {P Q : Polynomial (ZMod p)} (hP : P.natDegree ≤ k) (hQ : Q.natDegree ≤ k)
    (h : ∀ a : Fin (k + 1), P.eval (a.val : ZMod p) = Q.eval (a.val : ZMod p)) :
    P = Q := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let e : Fin (k + 1) ↪ ZMod p :=
    ⟨fun a => a.val, fun a b hab => Fin.ext <| by
      have hv := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt (by omega : a.val < p),
        ZMod.val_natCast_of_lt (by omega : b.val < p)] at hv⟩
  by_contra hne
  have hr : ∀ z ∈ (Finset.univ.map e : Finset (ZMod p)), z ∈ (P - Q).roots := by
    intro z hz
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hz
    rw [mem_roots (sub_ne_zero.mpr hne), IsRoot, eval_sub]
    exact sub_eq_zero.mpr (h a)
  have hc := (card_le_degree_of_subset_roots (p := P - Q) (Z := Finset.univ.map e) hr).trans
    (natDegree_sub_le_of_le hP hQ)
  simp at hc

open Classical Polynomial in
theorem grid1808 {p k r : ℕ} (hp : p.Prime) (hk : k < p)
    (h : (Fin (r + 1) → ℕ) → ZMod p) :
    let T := (Fintype.piFinset (fun _ : Fin (r + 1) => Finset.Icc 1 k)).filter
      (fun ks => ∑ i, ks i = k)
    let A := fun (x y : ZMod p) => ∑ ks ∈ T,
      (∏ i : Fin (r + 1), (x + ((i : ℕ) : ZMod p) * y) ^ ks i) * h ks
    let B := fun (x y : ZMod p) => ∑ ks ∈ T,
      (∏ i : Fin (r + 1), (if (i : ℕ) = 0 then y else x + ((i : ℕ) : ZMod p) * y) ^ ks i) * h ks
    (∀ a b : Fin (k + 1), A (a.val : ZMod p) (b.val : ZMod p) =
      B (a.val : ZMod p) (b.val : ZMod p)) →
    ∀ x y : ZMod p, A x y = B x y := by
  intro T A B hg x y
  let W := fun (v : Fin (r + 1) → Polynomial (ZMod p)) => ∑ ks ∈ T,
    (∏ i : Fin (r + 1), v i ^ ks i) * C (h ks)
  have hW (v : Fin (r + 1) → Polynomial (ZMod p)) (hv : ∀ i, (v i).natDegree ≤ 1) :
      (W v).natDegree ≤ k := by
    apply natDegree_sum_le_of_forall_le
    intro ks hks
    have hkₛ : ∑ i, ks i = k := (Finset.mem_filter.mp hks).2
    refine (natDegree_mul_C_le _ _).trans ?_
    calc
      _ ≤ ∑ i, (v i ^ ks i).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ i, ks i := Finset.sum_le_sum (fun i _ => by
        simpa only [Nat.mul_one] using natDegree_pow_le_of_le (ks i) (hv i))
      _ = k := hkₛ
  let U := fun (x y : Polynomial (ZMod p)) (i : Fin (r + 1)) =>
    x + C ((i : ℕ) : ZMod p) * y
  let V := fun (x y : Polynomial (ZMod p)) (i : Fin (r + 1)) =>
    if (i : ℕ) = 0 then y else U x y i
  have hU {x y : Polynomial (ZMod p)} (hx : x.natDegree ≤ 1) (hy : y.natDegree ≤ 1)
      (i : Fin (r + 1)) : (U x y i).natDegree ≤ 1 :=
    natDegree_add_le_of_le hx ((natDegree_C_mul_le _ y).trans hy)
  have hV {x y : Polynomial (ZMod p)} (hx : x.natDegree ≤ 1) (hy : y.natDegree ≤ 1)
      (i : Fin (r + 1)) : (V x y i).natDegree ≤ 1 := by
    dsimp only [V]
    split
    · exact hy
    · exact hU hx hy i
  have eU (x y : Polynomial (ZMod p)) (t : ZMod p) :
      (W (U x y)).eval t = A (x.eval t) (y.eval t) := by
    simp only [W, U, A, eval_finsetSum, eval_mul, eval_prod, eval_pow, eval_C, eval_add]
  have eV (x y : Polynomial (ZMod p)) (t : ZMod p) :
      (W (V x y)).eval t = B (x.eval t) (y.eval t) := by
    simp only [W, V, U, B, eval_finsetSum, eval_mul, eval_prod, eval_pow, eval_C, eval_add,
      apply_ite]
  have hX : (X : Polynomial (ZMod p)).natDegree ≤ 1 := natDegree_X_le
  have hC (t : ZMod p) : (C t).natDegree ≤ 1 := by simp
  have hy (b : Fin (k + 1)) (t : ZMod p) : A t b.val = B t b.val := by
    have H := grid1808_line hp hk (hW _ (hU hX (hC b.val))) (hW _ (hV hX (hC b.val)))
      (fun a => by simpa only [eU, eV, eval_X, eval_C] using hg a b)
    simpa only [eU, eV, eval_X, eval_C] using congrArg (eval t) H
  have H := grid1808_line hp hk (hW _ (hU (hC x) hX)) (hW _ (hV (hC x) hX))
    (fun b => by simpa only [eU, eV, eval_X, eval_C] using hy b x)
  simpa only [eU, eV, eval_X, eval_C] using congrArg (eval y) H

lemma arbitrary_weights (grid : H2) (k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) (a b : ℚ) :
    ∃ P : ℕ, ∀ p : ℕ, p.Prime → P < p →
      wsum p k (seqA a b r) = wsum p k (seqB a b r) ∧
      wsumStar p k (seqA a b r) = wsumStar p k (seqB a b r) := by
  classical
  obtain ⟨P,hP⟩ := grid k r hk hr
  let D := ∑ i : Fin (r+1), ((i.val : ℚ) * b).den
  refine ⟨P + k + a.den + b.den + D, ?_⟩
  intro p hp hbound
  letI : Fact p.Prime := ⟨hp⟩
  have bound (i : Fin (r+1)) : ((i.val : ℚ) * b).den < p := by
    have h : ((i.val : ℚ) * b).den ≤ D :=
      Finset.single_le_sum (f := fun j : Fin (r+1) => ((j.val : ℚ) * b).den)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have qA := fun i => (cast_seq (p := p) a b i (by omega) (by omega) (bound i)).1
  have qB := fun i => (cast_seq (p := p) a b i (by omega) (by omega) (bound i)).2
  have nA := fun u v (i : Fin (r+1)) => (nat_seq (p := p) u v i).1
  have nB := fun u v (i : Fin (r+1)) => (nat_seq (p := p) u v i).2
  constructor
  · simp only [wsum, qA, qB]
    apply grid1808 hp (by omega : k < p) (fun ks : Fin (r+1) → ℕ => harm p ks)
    intro u v
    simpa only [wsum, nA, nB] using (hP p hp (by omega) u v).1
  · simp only [wsumStar, qA, qB]
    apply grid1808 hp (by omega : k < p) (fun ks : Fin (r+1) → ℕ => harmStar p ks)
    intro u v
    simpa only [wsumStar, nA, nB] using (hP p hp (by omega) u v).2

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1808_00844.main := by
  intro oddCase grid k r hk hr
  have arbitrary := arbitrary_weights grid k r hk hr
  refine ⟨?_, oddCase k r hk hr, arbitrary⟩
  obtain ⟨P,hP⟩ := arbitrary 0 1
  refine ⟨P, fun p hp hbound => ?_⟩
  have same : seqB 0 1 r = seq9 r := by funext i; simp [seqB, seq9]
  obtain ⟨h,hs⟩ := hP p hp hbound
  rw [same] at h hs
  exact ⟨h.symm.trans (initial_zero p k r).1, hs.symm.trans (initial_zero p k r).2⟩

end OMA.R_arxiv_1808_00844_R1
