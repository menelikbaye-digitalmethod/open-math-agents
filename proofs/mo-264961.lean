import OMAStatements.S_mo_264961
import Mathlib

/-!
Part 1: in the asker's block every value v reappears 3 or 6 places later, at most v + 1 places on.
Part 2: from feasibility every value v appears in every window of v + 1 consecutive places after
all values have occurred once. A depth-first search, checked by the kernel, shows that no word of
length 20 over 2, 3, 4, 5 has that window property.
-/

namespace Mo264961Proof

open OMA.S_mo_264961

theorem next_occ (i : ℕ) : ∃ k, i < k ∧ k ≤ i + askerSeq i + 1 ∧ askerSeq k = askerSeq i := by
  have h6 : i % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have e3 : (i + 3) % 6 = (i % 6 + 3) % 6 := by omega
  have e6 : (i + 6) % 6 = i % 6 := by omega
  unfold askerSeq
  interval_cases h : i % 6
  · exact ⟨i + 3, by omega, by simp, by rw [e3]; rfl⟩
  · exact ⟨i + 6, by omega, by simp, by rw [e6]⟩
  · exact ⟨i + 3, by omega, by simp, by rw [e3]; rfl⟩
  · exact ⟨i + 3, by omega, by simp, by rw [e3]; rfl⟩
  · exact ⟨i + 6, by omega, by simp, by rw [e6]⟩
  · exact ⟨i + 3, by omega, by simp, by rw [e3]; rfl⟩

theorem part1 : Feasible {2, 4, 5, 6} askerSeq := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have h6 : i % 6 < 6 := Nat.mod_lt _ (by norm_num)
    unfold askerSeq
    interval_cases i % 6 <;> simp
  · intro s hs N
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    have key : ∀ r < 6, askerSeq (6 * N + r) = [2, 6, 4, 2, 5, 4].getD r 0 := by
      intro r hr
      unfold askerSeq
      congr 1
      omega
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨6 * N, by omega, by simpa using key 0 (by norm_num)⟩
    · exact ⟨6 * N + 2, by omega, by simpa using key 2 (by norm_num)⟩
    · exact ⟨6 * N + 4, by omega, by simpa using key 4 (by norm_num)⟩
    · exact ⟨6 * N + 1, by omega, by simpa using key 1 (by norm_num)⟩
  · intro i j hij _ hnone
    obtain ⟨k, hik, hk, hck⟩ := next_occ i
    by_contra hcon
    exact hnone k hik (by omega) hck

/-- Valid extension check on reversed words (newest letter first). -/
def okApp (w : List ℕ) : Bool :=
  [2, 3, 4, 5].all fun v => decide (w.length < v + 1) || (w.take (v + 1)).contains v

/-- `ext n w`: some word of `n` more letters keeps every prefix valid. -/
def ext : ℕ → List ℕ → Bool
  | 0, _ => true
  | n + 1, w => [2, 3, 4, 5].any fun v => okApp (v :: w) && ext n (v :: w)

theorem ext_20 : ext 20 [] = false := by decide +kernel

/-- The reversed word `c (M + k - 1), ..., c M`. -/
def rw (c : ℕ → ℕ) (M : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => c (M + k) :: rw c M k

theorem rw_length (c : ℕ → ℕ) (M : ℕ) : ∀ k, (rw c M k).length = k := by
  intro k; induction k with
  | zero => rfl
  | succ k ih => simp [rw, ih]

theorem mem_take_rw (c : ℕ → ℕ) (M : ℕ) :
    ∀ v k t, t ≤ v → t ≤ k → c (M + k - t) ∈ (rw c M (k + 1)).take (v + 1) := by
  intro v
  induction v with
  | zero =>
    intro k t ht _
    have : t = 0 := by omega
    subst this
    simp [rw]
  | succ v ih =>
    intro k t ht htk
    rcases t with _ | t
    · simp [rw]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have h := ih k' t (by omega) (by omega)
      have e : M + (k' + 1) - (t + 1) = M + k' - t := by omega
      rw [e]
      show c (M + k' - t) ∈ (c (M + (k' + 1)) :: rw c M (k' + 1)).take (v + 1 + 1)
      rw [List.take_succ_cons]
      exact List.mem_cons_of_mem _ h

theorem part2 : ¬ ∃ c : ℕ → ℕ, Feasible {2, 3, 4, 5} c := by
  rintro ⟨c, hval, hinf, hgap⟩
  have hv : ∀ i, c i = 2 ∨ c i = 3 ∨ c i = 4 ∨ c i = 5 := by
    intro i; simpa using hval i
  -- next occurrence within c i + 1 places
  have hnext : ∀ i, ∃ j, i < j ∧ j ≤ i + c i + 1 ∧ c j = c i := by
    intro i
    have hex : ∃ j, i + 1 ≤ j ∧ c j = c i := hinf (c i) (hval i) (i + 1)
    classical
    let j := Nat.find hex
    have hj : i + 1 ≤ j ∧ c j = c i := Nat.find_spec hex
    refine ⟨j, by omega, ?_, hj.2⟩
    have := hgap i j (by omega) hj.2.symm (fun k hik hkj hck =>
      Nat.find_min hex hkj ⟨by omega, hck⟩)
    omega
  -- after a first occurrence a, every window [p, p + v] contains v
  have hwin : ∀ a, ∀ p, a ≤ p → ∃ q, p ≤ q ∧ q ≤ p + c a ∧ c q = c a := by
    intro a p hap
    induction p, hap using Nat.le_induction with
    | base => exact ⟨a, le_rfl, by omega, rfl⟩
    | succ p hap ih =>
      obtain ⟨q, hpq, hqp, hcq⟩ := ih
      rcases Nat.eq_or_lt_of_le hpq with h | h
      · subst h
        obtain ⟨j, hqj, hj, hcj⟩ := hnext p
        exact ⟨j, by omega, by rw [hcq] at hj; omega, by rw [hcj, hcq]⟩
      · exact ⟨q, by omega, by omega, hcq⟩
  have occ : ∀ v ∈ ({2, 3, 4, 5} : Set ℕ), ∃ a, c a = v := by
    intro v hv
    obtain ⟨a, -, ha⟩ := hinf v hv 0
    exact ⟨a, ha⟩
  obtain ⟨a2, h2⟩ := occ 2 (by simp)
  obtain ⟨a3, h3⟩ := occ 3 (by simp)
  obtain ⟨a4, h4⟩ := occ 4 (by simp)
  obtain ⟨a5, h5⟩ := occ 5 (by simp)
  set M := a2 + a3 + a4 + a5 with hM
  have window : ∀ v, v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 → ∀ p, M ≤ p →
      ∃ q, p ≤ q ∧ q ≤ p + v ∧ c q = v := by
    intro v hv p hp
    rcases hv with rfl | rfl | rfl | rfl
    · simpa [h2] using hwin a2 p (by omega)
    · simpa [h3] using hwin a3 p (by omega)
    · simpa [h4] using hwin a4 p (by omega)
    · simpa [h5] using hwin a5 p (by omega)
  have hok : ∀ k, okApp (rw c M (k + 1)) = true := by
    intro k
    unfold okApp
    rw [List.all_eq_true]
    intro v hvmem
    have hv' : v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by simpa using hvmem
    rw [rw_length]
    by_cases hk : k + 1 < v + 1
    · simp [hk]
    · obtain ⟨q, hq1, hq2, hcq⟩ := window v hv' (M + k - v) (by omega)
      have hm := mem_take_rw c M v k (M + k - q) (by omega) (by omega)
      have e : M + k - (M + k - q) = q := by omega
      rw [e, hcq] at hm
      simp [hm]
  have hext : ∀ n k, ext n (rw c M k) = true := by
    intro n
    induction n with
    | zero => intro k; rfl
    | succ n ih =>
      intro k
      unfold ext
      rw [List.any_eq_true]
      refine ⟨c (M + k), ?_, ?_⟩
      · rcases hv (M + k) with h | h | h | h <;> simp [h]
      · have h1 := hok k
        have h2 := ih (k + 1)
        simp only [rw] at h1 h2
        simp [h1, h2]
  have := hext 20 0
  simp only [rw] at this
  rw [ext_20] at this
  exact absurd this (by decide)

theorem solution_main : Feasible {2, 4, 5, 6} askerSeq ∧ ¬ ∃ c : ℕ → ℕ, Feasible {2, 3, 4, 5} c :=
  ⟨part1, part2⟩

end Mo264961Proof

theorem OMA.solution : type_of% @OMA.S_mo_264961.main :=
  Mo264961Proof.solution_main
