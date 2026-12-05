import OMAStatements.S_oeis_a358093

namespace OMA.R_oeis_a358093_R1
open OMA.S_oeis_a358093

/-- Reachability for the recurrence on kernels alone. -/
def H1 : Prop := ∀ u : ℕ → ℕ, u 0 = 1 → u 1 = 2 →
  (∀ n, u (n + 2) = rad (u n + u (n + 1))) → ∀ m : ℕ, 1 < m → ∃ i, u i = rad m

/-- Recurrence of each attained nontrivial kernel. -/
def H2 : Prop := ∀ u : ℕ → ℕ, u 0 = 1 → u 1 = 2 →
  (∀ n, u (n + 2) = rad (u n + u (n + 1))) → ∀ m : ℕ, 1 < m →
    (∃ i, u i = rad m) → {i | u i = rad m}.Infinite

lemma rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma choice_spec (l : List ℕ) : 0 < next l ∧ next l ∉ l ∧
    rad (next l) = rad (rad (l.headD 0) + rad (l.tail.headD 0)) := by
  let s := rad (l.headD 0) + rad (l.tail.headD 0)
  have hs : 2 ≤ s := by dsimp [s]; have := rad_pos (l.headD 0); have := rad_pos (l.tail.headD 0); omega
  have big : l.sum < s^(l.sum + 1) := lt_trans (by omega : l.sum < l.sum + 1)
    ((l.sum + 1).lt_two_pow_self.trans_le (Nat.pow_le_pow_left hs _))
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ l ∧ rad m = rad s})
  refine ⟨s^(l.sum + 1),by omega,fun h => big.not_ge (List.le_sum_of_mem h),?_⟩
  simp [rad,Nat.primeFactors_pow_succ,s]

lemma length_terms (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms,ih]

lemma distinct (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => simp [terms]
  | succ k ih => exact List.nodup_cons.mpr ⟨(choice_spec _).2.1,ih⟩

lemma stable {u v i : ℕ} (uv : u ≤ v) (hi : i < u + 2) :
    (terms v).reverse.getD i 0 = (terms u).reverse.getD i 0 := by
  induction v, uv using Nat.le_induction with
  | base => rfl
  | succ v hv ih =>
    rw [terms,List.reverse_cons,List.getD_append _ _ _ _ (by simp [length_terms]; omega)]
    exact ih

lemma value (k i : ℕ) (hi : i < k + 2) : (terms k).reverse.getD i 0 = a (i + 1) := by
  have left := stable (le_max_left k (i + 1)) hi
  have right := stable (le_max_right k (i + 1)) (by omega : i < i + 1 + 2)
  simpa [a] using left.symm.trans right

lemma seed : a 1 = 1 ∧ a 2 = 2 := by
  exact ⟨(value 0 0 (by decide)).symm.trans rfl,(value 0 1 (by decide)).symm.trans rfl⟩

lemma appended (k : ℕ) : a (k + 3) = next (terms k) := by
  rw [← value (k + 1) (k + 2) (by omega),terms,List.reverse_cons,List.getD_append_right]
  · simp [length_terms]
  · simp [length_terms]

lemma heads (k : ℕ) : (terms k).headD 0 = a (k + 2) ∧ (terms k).tail.headD 0 = a (k + 1) := by
  induction k with
  | zero => exact ⟨seed.2.symm,seed.1.symm⟩
  | succ k ih => exact ⟨(appended k).symm,ih.1⟩

lemma shifted_inj : Function.Injective (fun i : ℕ => a (i + 1)) := by
  intro i j eq
  let k := max i j
  have li : i < (terms k).reverse.length := by simp [length_terms,k]; omega
  have lj : j < (terms k).reverse.length := by simp [length_terms,k]; omega
  apply congrArg Fin.val (a₁ := (⟨i,li⟩ : Fin (terms k).reverse.length)) (a₂ := ⟨j,lj⟩)
  apply List.nodup_iff_injective_getElem.mp (List.nodup_reverse.mpr (distinct k))
  change (terms k).reverse[i] = (terms k).reverse[j]
  rw [← List.getD_eq_getElem _ 0 li,← List.getD_eq_getElem _ 0 lj]
  exact (value k i (by simpa [length_terms] using li)).trans
    (eq.trans (value k j (by simpa [length_terms] using lj)).symm)

lemma indexed_mem {m k : ℕ} (hm : m ∈ terms k) : ∃ i, a (i + 1) = m := by
  have h : m ∈ (terms k).reverse := List.mem_reverse.mpr hm
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
  refine ⟨i,(value k i (by simpa [length_terms] using hi)).symm.trans ?_⟩
  rwa [List.getD_eq_getElem _ 0 hi]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358093.main := by
  intro reach recur
  let u (i : ℕ) := rad (a (i + 1))
  have u0 : u 0 = 1 := by simp [u,seed.1,rad]
  have u1 : u 1 = 2 := by change rad (a 2) = 2; simp [seed.2,rad,Nat.prime_two.primeFactors]
  have step (k : ℕ) : u (k + 2) = rad (u k + u (k + 1)) := by
    change rad (a (k + 3)) = rad (rad (a (k + 1)) + rad (a (k + 2)))
    rw [appended,(choice_spec _).2.2,(heads k).1,(heads k).2,add_comm]
  refine ⟨?_,?_,?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n
    rcases n with _|(_|(_|k))
    · omega
    · simp [seed.1]
    · simp [seed.2]
    · exact appended k ▸ (choice_spec _).1
  · intro i hi j hj e
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    obtain ⟨v,rfl⟩ : ∃ v, i = v + 1 := ⟨i-1,by omega⟩
    obtain ⟨w,rfl⟩ : ∃ w, j = w + 1 := ⟨j-1,by omega⟩
    exact congrArg (·+1) (shifted_inj e)
  · intro m hm
    change 1 ≤ m at hm
    by_cases one : m = 1
    · exact ⟨1,by decide,seed.1.trans one.symm⟩
    have freq := recur u u0 u1 step m (by omega) (reach u u0 u1 step m (by omega))
    by_contra missing
    have absent (i : ℕ) : a (i + 1) ≠ m := fun eq => missing ⟨i + 1,by change 1 ≤ i + 1; omega,eq⟩
    apply (freq.image shifted_inj.injOn)
    apply (Set.finite_le_nat m).subset
    rintro n ⟨i,hi,rfl⟩
    change a (i + 1) ≤ m
    change u i = rad m at hi
    rcases i with _|(_|k)
    · simpa [seed.1] using hm
    · rw [show 1 + 1 = 2 by decide,seed.2]; omega
    · rw [appended]
      apply Nat.sInf_le
      refine ⟨by omega,fun h => ?_,?_⟩
      · obtain ⟨i,ei⟩ := indexed_mem h
        exact absent i ei
      · rw [← hi]
        change rad (a (k + 3)) = _
        rw [appended,(choice_spec _).2.2]

end OMA.R_oeis_a358093_R1
