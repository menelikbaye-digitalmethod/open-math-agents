import OMAStatements.S_oeis_a152009
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.Ring

/-! # Stabilization of the iterated L-sieve

For any infinite increasing list of positive deletion positions with infinite
complement, the first k entries agree with the positive triangular numbers
after 2*k-1 transforms and at every later stage (k ≥ 1). With zero-based
coordinates this bound reads 2*i+1 for the entry at index i.

One transform preserves a triangular prefix and puts the next entry at
least at its triangular value. The following transform attains equality.
The rank bounds use the number of deleted and retained positions below each
cutoff.

Source: https://oeis.org/A152009 (John W. Layman, 2008).
-/

namespace OMA.S_oeis_a152009

theorem sieve_strict (f : ℕ → ℕ) (hi : (Set.range f)ᶜ.Infinite) : StrictMono (sieve f) := by
  have hn : StrictMono (Nat.nth (fun x => x ∉ Set.range f)) := Nat.nth_strictMono hi
  apply strictMono_nat_of_lt_succ
  intro n
  change sieve f n < Nat.nth (fun x => x ∉ Set.range f) (sieve f n) + 1
  exact Nat.lt_succ_of_le hn.le_apply

theorem sieve_coinfinite (f : ℕ → ℕ) (hi : (Set.range f)ᶜ.Infinite) :
    (Set.range (sieve f))ᶜ.Infinite := by
  let e := Nat.nth (fun x => x ∉ Set.range f)
  have he : StrictMono e := Nat.nth_strictMono hi
  have hskip : f 0 < e (f 0) := by
    apply lt_of_le_of_ne he.le_apply
    intro hx
    have hmiss : e (f 0) ∉ Set.range f := Nat.nth_mem_of_infinite hi (f 0)
    exact hmiss ⟨0,hx⟩
  have hgap (j : ℕ) (hj : f 0 ≤ j) : j < e j := by
    have h := he.add_le_nat (j-f 0) (f 0)
    rw [Nat.sub_add_cancel hj] at h
    omega
  have hs := sieve_strict f hi
  apply Set.infinite_of_forall_exists_gt
  intro a
  let k := max a (f 0)
  have hk : k ≤ sieve f k := hs.le_apply
  have ha : a ≤ k := le_max_left _ _
  have hf : f 0 ≤ k := le_max_right _ _
  refine ⟨sieve f k + 1, ?_, by omega⟩
  rintro ⟨m, hm⟩
  by_cases hm' : m ≤ k
  · have h := hs.monotone hm'
    omega
  · have h := hs.monotone (by omega : k + 1 ≤ m)
    change e (sieve f k) + 1 ≤ sieve f m at h
    have := hgap (sieve f k) (le_trans hf hk)
    omega

end OMA.S_oeis_a152009

namespace OMA.S_oeis_a152009

private theorem rank_partition (f : ℕ → ℕ) (x : ℕ) :
    ∀ [DecidablePred (fun n => n ∈ Set.range f)] [DecidablePred (fun n => n ∉ Set.range f)],
      ((Finset.range x).filter (fun n => n ∈ Set.range f)).card +
        Nat.count (fun n => n ∉ Set.range f) x = x := by
  intro _ _
  rw [Nat.count_eq_card_filter_range]
  simpa using (Finset.card_filter_add_card_filter_not (s := Finset.range x)
    (fun n => n ∈ Set.range f))

theorem rank_lower (f : ℕ → ℕ) (hf : StrictMono f) (hi : (Set.range f)ᶜ.Infinite)
    (k : ℕ) (hp : ∀ i ≤ k, f i = tri i) :
    tri (k+1) ≤ Nat.nth (fun x => x ∉ Set.range f) (tri k) + 1 := by
  classical
  let x := tri k + k + 1
  have hsub : (Finset.range (k+1)).image f ⊆
      (Finset.range x).filter (fun n => n ∈ Set.range f) := by
    intro z hz
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hz
    have hle : f i ≤ tri k := (hf.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hi'))).trans_eq
      (hp k le_rfl)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [x]; omega), ⟨i,rfl⟩⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf.injective, Finset.card_range] at hcard
  have hsplit := rank_partition f x
  have hcount : Nat.count (fun n => n ∉ Set.range f) x ≤ tri k := by
    dsimp [x] at hsplit
    dsimp [x] at hcard
    dsimp [x]
    omega
  have hlow := (Nat.count_le_iff_le_nth (p := fun n => n ∉ Set.range f) hi).mp hcount
  change tri k + k + 2 ≤ _
  dsimp [x] at hlow
  omega

theorem rank_exact (f : ℕ → ℕ) (hf : StrictMono f) (hi : (Set.range f)ᶜ.Infinite)
    (k : ℕ) (hp : ∀ i ≤ k, f i = tri i) (hn : tri (k+1) ≤ f (k+1)) :
    Nat.nth (fun x => x ∉ Set.range f) (tri k) + 1 = tri (k+1) := by
  classical
  have hsub : (Finset.range (tri (k+1))).filter (fun n => n ∈ Set.range f) ⊆
      (Finset.range (k+1)).image f := by
    intro z hz
    obtain ⟨hlt, i, rfl⟩ := Finset.mem_filter.mp hz
    have hlt' := (Finset.mem_range.mp hlt).trans_le hn
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (hf.lt_iff_lt.mp hlt'), rfl⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf.injective, Finset.card_range] at hcard
  have hsplit := rank_partition f (tri (k+1))
  have hcount : tri k < Nat.count (fun n => n ∉ Set.range f) (tri (k+1)) := by
    have htri : tri (k+1) = tri k + k + 2 := rfl
    omega
  exact Nat.le_antisymm (Nat.nth_lt_of_lt_count hcount) (rank_lower f hf hi k hp)

end OMA.S_oeis_a152009

namespace OMA.S_oeis_a152009

private def Prefix (f : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ i ≤ k, f i = tri i

private theorem preserve_prefix {f : ℕ → ℕ} (hf : StrictMono f)
    (hc : (Set.range f)ᶜ.Infinite) {k : ℕ} (h : Prefix f k) :
    Prefix (sieve f) k := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    change step f (sieve f i) = tri (i+1)
    rw [ih (by omega)]
    exact rank_exact f hf hc i (fun j hj => h j (by omega)) (h (i+1) hi).symm.le

private theorem extend_prefix {f : ℕ → ℕ} (hf : StrictMono f)
    (hc : (Set.range f)ᶜ.Infinite) {k : ℕ} (h : Prefix f k) :
    Prefix (sieve (sieve f)) (k+1) := by
  have first := preserve_prefix hf hc h
  have hs := sieve_strict f hc
  have hi := sieve_coinfinite f hc
  have second := preserve_prefix hs hi first
  have next : tri (k+1) ≤ sieve f (k+1) := by
    change tri (k+1) ≤ step f (sieve f k)
    rw [first k (by omega)]
    exact rank_lower f hf hc k h
  intro i hle
  rcases Nat.lt_or_eq_of_le hle with hlt | rfl
  · exact second i (by omega)
  · change step (sieve f) (sieve (sieve f) k) = tri (k+1)
    rw [second k (by omega)]
    exact rank_exact (sieve f) hs hi k first next

private theorem valid_iterate (f : ℕ → ℕ)
    (hc : (Set.range f)ᶜ.Infinite) (m : ℕ) (hm : 0 < m) :
    StrictMono (sieve^[m] f) ∧ (Set.range (sieve^[m] f))ᶜ.Infinite := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have prev : (Set.range (sieve^[m] f))ᶜ.Infinite := by
      cases m with
      | zero => exact hc
      | succ n => exact (ih (by omega)).2
    exact ⟨sieve_strict _ prev, sieve_coinfinite _ prev⟩

/-- The first `k+1` entries are permanently fixed after `2*k+1` transforms. -/
theorem stable_prefix (f : ℕ → ℕ)
    (hc : (Set.range f)ᶜ.Infinite) (k m : ℕ) (hm : 2*k+1 ≤ m) :
    ∀ i ≤ k, (sieve^[m] f) i = tri i := by
  induction k generalizing m with
  | zero =>
    obtain ⟨q, rfl⟩ : ∃ q, m = q+1 := ⟨m-1, by omega⟩
    rw [Function.iterate_succ_apply']
    intro i hi
    obtain rfl : i = 0 := by omega
    rfl
  | succ k ih =>
    obtain ⟨q, rfl⟩ : ∃ q, m = q+2 := ⟨m-2, by omega⟩
    have h := ih q (by omega)
    obtain ⟨hs,hi⟩ := valid_iterate f hc q (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact extend_prefix hs hi h

private theorem triangular_formula (k : ℕ) :
    tri k + 1 = (k+1)*(k+2)/2 := by
  have double : ∀ i, (tri i + 1)*2 = (i+1)*(i+2) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      calc
        (tri (i+1) + 1)*2 = (tri i + 1)*2 + 2*(i+2) := by rw [tri]; omega
        _ = (i+1+1)*(i+1+2) := by rw [ih]; ring
  rw [← double k]
  omega

end OMA.S_oeis_a152009

theorem OMA.solution : type_of% @OMA.S_oeis_a152009.main := by
  intro f hc k
  refine ⟨2*k+1, ?_⟩
  intro m hm
  rw [OMA.S_oeis_a152009.stable_prefix f hc k m hm k (by omega)]
  exact OMA.S_oeis_a152009.triangular_formula k
