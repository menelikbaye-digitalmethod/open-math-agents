import OMAStatements.S_mo_430201
import Mathlib

namespace OMA.P_mo_430201

open OMA.S_mo_430201

private def FreeOn {α : Type*} (s : Finset α) (code : α → List Bool) : Prop :=
  ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → code i <+: code j → i = j

private theorem trivialCode {α : Type*} (s : Finset α) (code : α → List Bool)
    (h : ∀ i ∈ s, ∀ j ∈ s, i = j) :
    ∃ shorter : α → List Bool, FreeOn s shorter ∧
      (∀ i ∈ s, (shorter i).length < s.card) ∧
      ∀ i ∈ s, ∀ b, (shorter i).count b ≤ (code i).count b := by
  refine ⟨fun _ => [], ?_, ?_, by simp⟩
  · intro i hi j hj _
    exact h i hi j hj
  · exact fun i hi => by simpa using Finset.card_pos.mpr ⟨i, hi⟩

-- Split at the first bit. Omit that bit when all words take the same branch.
-- When both branches occur, each branch has strictly fewer symbols.
private theorem compress {α : Type*} [DecidableEq α] (depth : ℕ) (s : Finset α)
    (code : α → List Bool) (hfree : FreeOn s code)
    (hdepth : ∀ i ∈ s, (code i).length ≤ depth) :
    ∃ shorter : α → List Bool, FreeOn s shorter ∧
      (∀ i ∈ s, (shorter i).length < s.card) ∧
      ∀ i ∈ s, ∀ b, (shorter i).count b ≤ (code i).count b := by
  classical
  induction depth generalizing s code with
  | zero =>
    apply trivialCode s code
    intro i hi j hj
    have hempty : code i = [] :=
      List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hdepth i hi))
    exact hfree hi hj (by simp [hempty])
  | succ depth ih =>
    by_cases hempty : ∃ i ∈ s, code i = []
    · apply trivialCode
      obtain ⟨i, hi, hci⟩ := hempty
      intro j hj k hk
      exact (hfree hi hj (by simp [hci])).symm.trans (hfree hi hk (by simp [hci]))
    let head (i : α) := (code i).headD false
    let branch (b : Bool) := s.filter (fun i => head i = b)
    have memBranch (b : Bool) (i : α) : i ∈ branch b ↔ i ∈ s ∧ head i = b :=
      Finset.mem_filter
    have branchSub (b : Bool) : branch b ⊆ s :=
      fun i hi => ((memBranch b i).mp hi).1
    have headTail (b : Bool) (i : α) (hi : i ∈ branch b) :
        b :: (code i).tail = code i := by
      rcases (memBranch b i).mp hi with ⟨his, hhead⟩
      cases hci : code i with
      | nil => exact (hempty ⟨i, his, hci⟩).elim
      | cons x xs =>
        have hxb : x = b := by simpa [head, hci] using hhead
        simp [hxb]
    have branchFree (b : Bool) : FreeOn (branch b) (fun i => (code i).tail) := by
      intro i hi j hj hp
      apply hfree (branchSub b hi) (branchSub b hj)
      have hcons : b :: (code i).tail <+: b :: (code j).tail :=
        List.cons_prefix_cons.mpr ⟨rfl, hp⟩
      simpa only [headTail b i hi, headTail b j hj] using hcons
    have branchDepth (b : Bool) (i : α) (hi : i ∈ branch b) :
        (code i).tail.length ≤ depth := by
      have h : (b :: (code i).tail).length ≤ depth + 1 := by
        rw [headTail b i hi]
        exact hdepth i (branchSub b hi)
      simp only [List.length_cons] at h
      omega
    choose shortened shortFree shortLength shortCount using
      fun b => ih (branch b) (fun i => (code i).tail) (branchFree b) (branchDepth b)
    by_cases hboth : ∀ b, (branch b).Nonempty
    · have branchSmaller (b : Bool) : (branch b).card < s.card := by
        obtain ⟨i, hi⟩ := hboth (!b)
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨branchSub b, ?_⟩
        intro heq
        have hib : i ∈ branch b := by
          rw [heq]
          exact branchSub (!b) hi
        have h : b = !b := ((memBranch b i).mp hib).2.symm.trans
          ((memBranch (!b) i).mp hi).2
        cases b <;> simp at h
      have ownBranch (i : α) (hi : i ∈ s) : i ∈ branch (head i) :=
        (memBranch (head i) i).mpr ⟨hi, rfl⟩
      refine ⟨fun i => head i :: shortened (head i) i, ?_, ?_, ?_⟩
      · intro i hi j hj hp
        rcases List.cons_prefix_cons.mp hp with ⟨hheads, htail⟩
        have hj' : j ∈ branch (head i) := hheads.symm ▸ ownBranch j hj
        apply shortFree (head i) (ownBranch i hi) hj'
        simpa only [hheads] using htail
      · intro i hi
        have hl := shortLength (head i) i (ownBranch i hi)
        have hb := branchSmaller (head i)
        simp only [List.length_cons]
        omega
      · intro i hi b
        have htail := shortCount (head i) i (ownBranch i hi) b
        have hcons : (head i :: shortened (head i) i).count b ≤
            (head i :: (code i).tail).count b := by
          simpa only [List.count_cons] using
            Nat.add_le_add_right htail (if head i == b then 1 else 0)
        simpa only [headTail (head i) i (ownBranch i hi)] using hcons
    · obtain ⟨b, hb⟩ := not_forall.mp hboth
      have soleBranch (i : α) (hi : i ∈ s) : i ∈ branch (!b) := by
        have hne : head i ≠ b := fun heq => hb ⟨i, (memBranch b i).mpr ⟨hi, heq⟩⟩
        refine (memBranch (!b) i).mpr ⟨hi, ?_⟩
        cases b <;> simpa using hne
      refine ⟨shortened (!b), ?_, ?_, ?_⟩
      · intro i hi j hj hp
        exact shortFree (!b) (soleBranch i hi) (soleBranch j hj) hp
      · exact fun i hi => (shortLength (!b) i (soleBranch i hi)).trans_le
          (Finset.card_le_card (branchSub (!b)))
      · intro i hi x
        have htail := shortCount (!b) i (soleBranch i hi) x
        have hcons : (shortened (!b) i).count x ≤ ((!b) :: (code i).tail).count x :=
          htail.trans List.count_le_count_cons
        simpa only [headTail (!b) i (soleBranch i hi)] using hcons

set_option maxHeartbeats 1000000 in
private theorem costMonoLeft {a c b : ℚ} (ha : 0 ≤ a) (hac : a ≤ c) (hb : 0 ≤ b) :
    a * b / (a + b) ≤ c * b / (c + b) := by
  by_cases h : a + b = 0
  · rw [h, div_zero]
    exact div_nonneg (mul_nonneg (ha.trans hac) hb) (add_nonneg (ha.trans hac) hb)
  have hab : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
  have hcb : 0 < c + b := hab.trans_le (add_le_add_left hac b)
  apply (div_le_div_iff₀ hab hcb).mpr
  calc
    a * b * (c + b) = a * c * b + a * b ^ 2 := by ring
    _ ≤ a * c * b + c * b ^ 2 :=
      add_le_add_right (mul_le_mul_of_nonneg_right hac (sq_nonneg b)) _
    _ = c * b * (a + b) := by ring

private theorem costMono {n : ℕ} (p : Fin n → ℕ) (c d : Fin n → List Bool)
    (h : ∀ i b, (c i).count b ≤ (d i).count b) : cost p c ≤ cost p d := by
  have ht (b : Bool) : (bitTotal p c b : ℚ) ≤ bitTotal p d b := by
    exact_mod_cast (Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left (p i) (h i b)) :
      bitTotal p c b ≤ bitTotal p d b)
  unfold cost
  refine (costMonoLeft (by positivity) (ht false) (by positivity)).trans ?_
  simpa only [mul_comm, add_comm] using
    (costMonoLeft (by positivity) (ht true) (by positivity : 0 ≤ (bitTotal p d false : ℚ)))

private theorem shortCode {n : ℕ} (hn : 1 < n) (code : Fin n → List Bool) (hc : IsCode code) :
    ∃ shorter : Fin n → List Bool, IsCode shorter ∧ (∀ i, (shorter i).length ≤ max 1 (n - 1)) ∧
      ∀ i b, (shorter i).count b ≤ (code i).count b := by
  classical
  obtain ⟨shorter, hf, hl, hb⟩ := compress (∑ i, (code i).length) Finset.univ code
    (by
      intro i _ j _ hp
      exact hc.2 i j hp)
    (fun i hi => Finset.single_le_sum (f := fun j => (code j).length) (by simp) hi)
  refine ⟨shorter, ⟨?_, fun i j => hf (Finset.mem_univ i) (Finset.mem_univ j)⟩,
    ?_, fun i => hb i (Finset.mem_univ i)⟩
  · intro i hi
    have hall (j : Fin n) : i = j :=
      hf (Finset.mem_univ i) (Finset.mem_univ j) (by simp [hi])
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, hn⟩ := by
      intro heq
      exact Nat.zero_ne_one (congrArg Fin.val heq)
    exact hne ((hall ⟨0, by omega⟩).symm.trans (hall ⟨1, hn⟩))
  · intro i
    have h := hl i (Finset.mem_univ i)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact (by omega : (shorter i).length ≤ n - 1).trans (le_max_right _ _)

private theorem optimalCode (n : ℕ) (hn : 0 < n) (p : Fin n → ℕ) :
    ∃ code : Fin n → List Bool, IsCode code ∧ (∀ i, (code i).length ≤ max 1 (n - 1)) ∧
      ∀ other : Fin n → List Bool, IsCode other → cost p code ≤ cost p other := by
  classical
  by_cases hsmall : n = 1
  · subst n
    refine ⟨fun _ => [false], ⟨by simp, fun i j _ => Subsingleton.elim i j⟩,
      by simp, ?_⟩
    intro other _
    have hz : bitTotal p (fun _ => [false]) true = 0 := by simp [bitTotal]
    unfold cost
    rw [hz]
    simpa using (div_nonneg (by positivity) (by positivity) :
      (bitTotal p other false : ℚ) * bitTotal p other true /
        (bitTotal p other false + bitTotal p other true) ≥ 0)
  have hn' : 1 < n := by omega
  let seed (i : Fin n) := List.ofFn (fun j : Fin n => decide (j = i))
  have seedLen (i : Fin n) : (seed i).length = n := List.length_ofFn
  have seedCode : IsCode seed := by
    refine ⟨?_, ?_⟩
    · intro i hi
      have h := seedLen i
      simp [hi] at h
      omega
    · intro i j hp
      have hget := hp.getElem (i := i.val) (by simp [seedLen, i.isLt])
      simpa [seed, eq_comm] using hget.symm
  let candidates : Set (Fin n → List Bool) :=
    {code | IsCode code ∧ ∀ i, (code i).length ≤ max 1 (n - 1)}
  have hfinite : candidates.Finite :=
    (Set.Finite.pi' (fun _ : Fin n => List.finite_length_le Bool (max 1 (n - 1)))).subset
      (fun _ h => h.2)
  obtain ⟨initial, hinitial, hinitialLen, _⟩ := shortCode hn' seed seedCode
  have hinit : initial ∈ hfinite.toFinset := hfinite.mem_toFinset.mpr ⟨hinitial, hinitialLen⟩
  obtain ⟨best, hbest, hmin⟩ := hfinite.toFinset.exists_min_image (cost p) ⟨initial, hinit⟩
  obtain ⟨hcode, hlength⟩ := hfinite.mem_toFinset.mp hbest
  refine ⟨best, hcode, hlength, ?_⟩
  intro other hother
  obtain ⟨shorter, hshort, hshortLen, hcount⟩ := shortCode hn' other hother
  exact (hmin shorter (hfinite.mem_toFinset.mpr ⟨hshort, hshortLen⟩)).trans
    (costMono p shorter other hcount)

end OMA.P_mo_430201

theorem OMA.solution : type_of% @OMA.S_mo_430201.main := by
  intro n hn p _
  exact OMA.P_mo_430201.optimalCode n hn p
