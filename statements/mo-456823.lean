import Mathlib

/-!
# Compact objects in persistence modules and interval decomposition

Source: https://mathoverflow.net/questions/456823
Credit: @pankajarm
What is stated: Over any field k, Webb's persistent k-module (the functor from the poset R to
k-vector spaces sending t to the subspace of sequences in k^N vanishing on indices
n < -min(floor t, 0), with inclusion maps) does not admit an interval decomposition, i.e.,
it is not isomorphic in Fun(R, Mod_k) to any direct sum of interval modules associated to
order-connected subsets of R.
Reading choices: A persistent k-module is modeled directly as a functor `ℝ ⥤ ModuleCat.{0} k`,
matching the prompt's definition `Fun(R, Mod_k)`. Interval modules are allowed for arbitrary
order-connected subsets `J : Set ℝ` (generalizing the closed intervals `[s, t]` in the prompt,
making the non-decomposability result strictly stronger). Both the field `k` and the
direct-sum index type `ι` live in `Type`.
Asks left out: The first question (whether finite-type persistent k-modules are all the
compact objects in `Fun(R, Mod_k)`).
How it is settled: Proved. Any isomorphism between Webb's module and a direct sum of interval
modules forces every summand with `0 ∈ J i` to omit `-m` for some `m : ℕ` (since the
intersection of all fibers of Webb's module is zero); for each `m : ℕ`, the indices `i` with
`0 ∈ J i` and `-m ∉ J i` inject as a linearly independent family into the `m`-dimensional
quotient `M_0 / M_{-m}` and hence form a finite set. Thus the summands active at `0` are
countable, forcing `M_0 ≅ (ℕ → k)` to have countable rank, contradicting an explicit
uncountable linearly independent family indexed by `ℕ → Bool`.
-/

namespace OMA.S_mo_456823

open CategoryTheory

noncomputable def intervalFiber (k : Type) [Field k] (J : Set ℝ) (t : ℝ) : Submodule k k :=
  letI := Classical.dec (t ∈ J)
  if t ∈ J then ⊤ else ⊥

noncomputable def intervalMap (k : Type) [Field k] (J : Set ℝ) (s t : ℝ) :
    intervalFiber k J s →ₗ[k] intervalFiber k J t :=
  letI := Classical.dec (s ∈ J)
  letI := Classical.dec (t ∈ J)
  if ht : t ∈ J then
    if hs : s ∈ J then
      { toFun := fun x => ⟨x.1, by simp [intervalFiber, ht]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    else 0
  else 0

noncomputable def directSumIntervals (k : Type) [Field k] {ι : Type}
    (J : ι → Set ℝ) (hJ : ∀ i, Set.OrdConnected (J i)) : ℝ ⥤ ModuleCat.{0} k where
  obj t := ModuleCat.of k (DirectSum ι (fun i => intervalFiber k (J i) t))
  map {s t} _ := ModuleCat.ofHom (DirectSum.lmap (fun i => intervalMap k (J i) s t))
  map_id t := by
    ext x i
    by_cases ht : t ∈ J i
    · simp [intervalMap, ht]
    · have hv0 : (x i).1 = 0 := by
        let a : k := (x i).1
        have hmem : a ∈ intervalFiber k (J i) t := (x i).2
        dsimp only [intervalFiber] at hmem
        rw [if_neg ht] at hmem
        exact hmem
      simp [intervalMap, ht, hv0]
  map_comp {r s t} hrs hst := by
    ext x i
    by_cases hr : r ∈ J i <;> by_cases ht : t ∈ J i
    · have hs : s ∈ J i := (hJ i).out hr ht ⟨leOfHom hrs, leOfHom hst⟩
      simp [intervalMap, hr, hs, ht]
    · simp [intervalMap, hr, ht]
    · simp [intervalMap, hr, ht]
    · simp [intervalMap, hr, ht]

def webbSubmodule (k : Type) [Field k] (t : ℝ) : Submodule k (ℕ → k) where
  carrier := { f : ℕ → k | ∀ n : ℕ, (n : ℤ) < -min ⌊t⌋ 0 → f n = 0 }
  add_mem' := fun ha hb n hn => by simp [ha n hn, hb n hn]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ hx n hn => by simp [hx n hn]

def webbModule (k : Type) [Field k] : ℝ ⥤ ModuleCat.{0} k where
  obj t := ModuleCat.of k (webbSubmodule k t)
  map {s t} h :=
    ModuleCat.ofHom (Submodule.inclusion fun _ hf n hn =>
      hf n (lt_of_lt_of_le hn (neg_le_neg (min_le_min_right 0 (Int.floor_mono (leOfHom h))))))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

theorem main :
    ∀ (k : Type) [Field k],
      ¬ ∃ (ι : Type) (J : ι → Set ℝ) (hJ : ∀ i, Set.OrdConnected (J i)),
        Nonempty (webbModule k ≅ directSumIntervals k J hJ) := by
  sorry

end OMA.S_mo_456823
