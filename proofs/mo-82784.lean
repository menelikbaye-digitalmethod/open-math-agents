import OMAStatements.S_mo_82784
import Mathlib

namespace W275a

open OMA.S_mo_82784

def D (f : ℕ → ℝ) : ℕ → ℕ → ℝ := fun x y => |f x - f y|

lemma gap_lt (f : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a) (hg : ∀ k, a ≤ f (k+1) - f k) :
    ∀ x y, x < y → a ≤ f y - f x := by
  intro x y hxy
  induction y, hxy using Nat.le_induction with
  | base => exact hg x
  | succ y hy ih => have := hg y; linarith

lemma gap_ne (f : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a) (hg : ∀ k, a ≤ f (k+1) - f k) :
    ∀ x y, x ≠ y → a ≤ |f x - f y| := by
  intro x y h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have := gap_lt f a ha hg x y h
    rw [abs_sub_comm]; exact le_trans this (le_abs_self _)
  · have := gap_lt f a ha hg y x h
    exact le_trans this (le_abs_self _)

lemma isMetric_D (f : ℕ → ℝ) (a : ℝ) (ha : 0 < a) (hg : ∀ k, a ≤ f (k+1) - f k) :
    IsMetric (D f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y; constructor
    · intro h; by_contra hne
      have := gap_ne f a ha.le hg x y hne
      simp only [D] at h; linarith
    · rintro rfl; simp [D]
  · intro x y; simp only [D]; exact abs_sub_comm _ _
  · intro x y z; simp only [D]; exact abs_sub_le _ _ _

lemma locFin_D (f : ℕ → ℝ) (hf : ∀ k : ℕ, (k:ℝ) - 1 ≤ f k) : LocallyFinite (D f) := by
  intro x r
  apply (Set.finite_Iic ⌈f x + r + 1⌉₊).subset
  intro y hy
  simp only [Set.mem_ofPred_eq, D] at hy
  simp only [Set.mem_Iic]
  have h1 := hf y
  have h3 := neg_abs_le (f x - f y)
  have h4 : (y:ℝ) ≤ ⌈f x + r + 1⌉₊ := le_trans (by linarith) (Nat.le_ceil _)
  exact_mod_cast h4

lemma rad_ge (f : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a) (hg : ∀ k, a ≤ f (k+1) - f k) (x : ℕ) :
    a ≤ rad (D f) x := by
  unfold rad
  refine le_csInf ⟨|f x - f (x+1)|, x+1, by omega, le_rfl⟩ ?_
  rintro r ⟨y, hy, hr⟩
  exact le_trans (gap_ne f a ha hg x y (Ne.symm hy)) hr

lemma rad_le (f : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a) (hg : ∀ k, a ≤ f (k+1) - f k) (x y : ℕ)
    (hy : y ≠ x) : rad (D f) x ≤ D f x y := by
  unfold rad
  refine csInf_le ⟨a, ?_⟩ ⟨y, hy, le_rfl⟩
  rintro r ⟨z, hz, hr⟩
  exact le_trans (gap_ne f a ha hg x z (Ne.symm hz)) hr

lemma chains (ds d : ℕ → ℕ → ℝ) (δ : ℝ) (hsym : ∀ x y, ds x y = ds y x)
    (hstep : ∀ k, ds (k+1) k ≤ 1) (hb : ∀ x, 1 ≤ rad d x + δ) : Chains ds d δ := by
  intro x y
  rcases le_total x y with h | h
  · refine ⟨y - x, fun i => x + i, rfl, by simp; omega, ?_⟩
    intro i hi
    show ds (x + (i+1)) (x+i) ≤ min (rad d (x + (i+1)) + δ) (rad d (x+i) + δ)
    rw [show x + (i+1) = (x+i) + 1 by ring]
    exact le_min (le_trans (hstep _) (hb _)) (le_trans (hstep _) (hb _))
  · refine ⟨x - y, fun i => x - i, by simp, by simp; omega, ?_⟩
    intro i hi
    show ds (x - (i+1)) (x - i) ≤ min (rad d (x - (i+1)) + δ) (rad d (x - i) + δ)
    have : x - i = (x - (i+1)) + 1 := by omega
    rw [this, hsym]
    exact le_min (le_trans (hstep _) (hb _)) (le_trans (hstep _) (hb _))

noncomputable def e (n : ℕ) : ℝ := 1 / ((n:ℝ) + 4)

noncomputable def fn (n k : ℕ) : ℝ := if k = 0 then 0 else (k:ℝ) - 1 + e n

lemma e_pos (n : ℕ) : 0 < e n := by unfold e; positivity

lemma e_le (n : ℕ) : e n ≤ 1 / 4 := by
  unfold e
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])

lemma fn_gap (n k : ℕ) : e n ≤ fn n (k+1) - fn n k ∧ fn n (k+1) - fn n k ≤ 1 := by
  have := e_le n
  rcases k with _ | k
  · simp [fn]
    linarith
  · simp only [fn, Nat.succ_ne_zero, if_false]
    push_cast
    constructor <;> linarith

lemma fn_ge (n k : ℕ) : (k:ℝ) - 1 ≤ fn n k := by
  have := e_pos n
  rcases k with _ | k
  · simp [fn]
  · simp only [fn, Nat.succ_ne_zero, if_false]; linarith

lemma cast_gap (k : ℕ) : (1:ℝ) ≤ ((k+1 : ℕ) : ℝ) - (k : ℝ) := by push_cast; linarith

lemma rad_cast (x : ℕ) : rad (D (fun k : ℕ => (k:ℝ))) x = 1 := by
  apply le_antisymm
  · refine le_trans (rad_le _ 1 zero_le_one cast_gap x (x+1) (by omega)) ?_
    simp [D]
  · exact rad_ge _ 1 zero_le_one cast_gap x

lemma rad_fn_ge (n x : ℕ) : e n ≤ rad (D (fn n)) x :=
  rad_ge _ _ (e_pos n).le (fun k => (fn_gap n k).1) x

lemma rad_fn_le (n x : ℕ) : rad (D (fn n)) x ≤ 1 := by
  refine le_trans (rad_le _ _ (e_pos n).le (fun k => (fn_gap n k).1) x (x+1) (by omega)) ?_
  simp only [D]
  rw [abs_sub_comm, abs_le]
  have := fn_gap n x
  constructor <;> linarith [e_pos n]

lemma rad_fn_0 (n : ℕ) : rad (D (fn n)) 0 ≤ e n := by
  refine le_trans (rad_le _ _ (e_pos n).le (fun k => (fn_gap n k).1) 0 1 (by omega)) ?_
  simp [D, fn, abs_of_pos (e_pos n)]

lemma rad_fn_2 (n : ℕ) : 1 ≤ rad (D (fn n)) 2 := by
  have he := e_pos n
  unfold rad
  refine le_csInf ⟨|fn n 2 - fn n 3|, 3, by omega, le_rfl⟩ ?_
  rintro r ⟨y, hy, hr⟩
  refine le_trans ?_ hr
  simp only [D, fn]
  rcases y with _ | _ | _ | y
  · simp; rw [abs_of_pos (by norm_num; linarith)]; norm_num; linarith
  · simp; norm_num
  · exact absurd rfl hy
  · simp only [Nat.succ_ne_zero, if_false, OfNat.ofNat_ne_zero]
    push_cast
    rw [abs_sub_comm, abs_of_nonneg (by linarith [(y.cast_nonneg : (0:ℝ) ≤ y)])]
    linarith [(y.cast_nonneg : (0:ℝ) ≤ y)]

lemma deltaConn_fn (n : ℕ) : DeltaConnected (D (fn n)) (1 - e n) := by
  have h4 := e_le n
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · intro x y
    have := rad_fn_ge n x; have := rad_fn_ge n y; have := rad_fn_le n x; have := rad_fn_le n y
    rw [abs_le]; constructor <;> linarith
  · intro δ' _ h
    have := h 2 0
    have h2 := rad_fn_2 n
    have h0 := rad_fn_0 n
    have := le_abs_self (rad (D (fn n)) 2 - rad (D (fn n)) 0)
    linarith
  · exact chains _ _ _ (fun x y => abs_sub_comm _ _)
      (fun k => by simp only [D]; rw [abs_le]; have := fn_gap n k; constructor <;> linarith [e_pos n])
      (fun x => by linarith [rad_fn_ge n x])

lemma offset (n x : ℕ) : 0 ≤ fn n x - ((x - 1 : ℕ) : ℝ) ∧ fn n x - ((x - 1 : ℕ) : ℝ) ≤ e n := by
  have := e_pos n
  rcases x with _ | x
  · simp [fn]; linarith
  · simp only [fn, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    push_cast
    constructor <;> linarith

lemma gh : GHTendsto (fun n => D (fn n)) (D (fun k : ℕ => (k:ℝ))) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn => ⟨fun x y => y = x - 1, fun x => ⟨x - 1, rfl⟩,
    fun y => ⟨y + 1, by simp⟩, ?_⟩⟩
  rintro x y x' y' rfl rfl
  have hen : e n ≤ 1 / ((N:ℝ) + 1) := by
    unfold e
    have : (N:ℝ) ≤ n := by exact_mod_cast hn
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have o1 := offset n x
  have o2 := offset n x'
  simp only [D]
  refine le_trans (abs_abs_sub_abs_le_abs_sub _ _) ?_
  rw [abs_le]
  constructor <;> linarith

end W275a

open W275a in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82784.main) := by
  intro H
  obtain ⟨δ, hT, hD⟩ := H ℕ (fun n => D (fn n)) (D (fun k : ℕ => (k:ℝ))) (fun n => 1 - e n)
    (fun n => isMetric_D _ _ (e_pos n) (fun k => (fn_gap n k).1))
    (isMetric_D _ 1 one_pos cast_gap)
    (fun n => locFin_D _ (fn_ge n))
    (locFin_D _ (fun k => by linarith))
    deltaConn_fn
    (fun n => chains _ _ _ (fun x y => abs_sub_comm _ _)
      (fun k => by simp only [D]; push_cast; norm_num)
      (fun x => by linarith [rad_fn_ge n x]))
    gh
  have hδ0 : δ ≤ 0 := hD.2.2.1 0 le_rfl (fun x y => by rw [rad_cast x, rad_cast y]; simp)
  have hev := hT.eventually (gt_mem_nhds (show δ < 1 / 2 by linarith))
  obtain ⟨n, hn⟩ := hev.exists
  have := e_le n
  linarith
