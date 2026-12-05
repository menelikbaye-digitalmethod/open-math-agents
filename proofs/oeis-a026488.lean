import OMAStatements.S_oeis_a026488

/- Clark Kimberling's conjecture, OEIS A026488. Statement PR #15218.
   First Lean proof and the two gap witnesses below are from PR #38120.
   Compare every prefix to the same explicit sequence. For a forbidden
   equality, move the subtracted term to the right: the product cannot
   be 2 modulo 3, so only the first two indices need separate treatment. -/

namespace Kimberling

private def term (n : ℕ) : ℕ := if n = 2 then 3 else if n = 1 then 1 else 3*n-5

private lemma tail {n : ℕ} (hn : 3 ≤ n) : term n = 3*n-5 := by
  simp [term, show n ≠ 2 by omega, show n ≠ 1 by omega]

private lemma residue {t : ℕ} (ht : 1 ≤ t) :
    (term t : ℤ) % 3 = if t = 2 then 0 else 1 := by
  unfold term
  split_ifs <;> omega

private lemma avoids {n i j k : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hjk : j ≤ k)
    (hkn : k ≤ n) (hn : 2 ≤ n) :
    (term i : ℤ) * term j - term k ≠ term n := by
  intro hit
  by_cases small : k ≤ 2
  · have : i ≤ 2 := by omega
    have : j ≤ 2 := by omega
    have possible : ∀ i j k : Fin 3, 1 ≤ i.val → i.val ≤ j.val → j.val ≤ k.val →
        (term i.val : ℤ) * term j.val - term k.val ≤ 0 ∨
        (term i.val : ℤ) * term j.val - term k.val = 6 := by decide
    have := possible ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, by omega⟩ hi hij hjk
    change (term i : ℤ) * term j - term k ≤ 0 ∨ (term i : ℤ) * term j - term k = 6 at this
    by_cases h : n = 2
    · subst n; change _ = (3 : ℤ) at hit; omega
    · rw [tail (by omega : 3 ≤ n)] at hit; omega
  · have eq : (term i : ℤ) * term j = term n + (term k : ℤ) := by linarith
    have hm := Int.mul_emod (term i : ℤ) (term j : ℤ) 3
    rw [eq, residue hi, residue (by omega : 1 ≤ j)] at hm
    have hk := residue (by omega : 1 ≤ k)
    have hN := residue (by omega : 1 ≤ n)
    split_ifs at hm hk hN <;> omega

private lemma next {a : ℕ → ℕ} (m : ℕ) (hm : 1 ≤ m)
    (known : ∀ t, 1 ≤ t → t ≤ m → a t = term t)
    (rule : OMA.S_oeis_a026488.IsA026488 a) : a (m+1) = term (m+1) := by
  rw [rule.2 m hm]
  apply IsLeast.csInf_eq
  constructor
  · constructor
    · rw [known m hm le_rfl]; unfold term; split_ifs <;> omega
    · intro i j k hi hij hjk hkm
      dsimp only
      have atIndex (t : ℕ) (ht : 1 ≤ t) (hb : t ≤ m+1) :
          (if t = m+1 then term (m+1) else a t) = term t := by
        split_ifs with h
        · rw [h]
        · exact known _ ht (by omega)
      simpa only [atIndex i hi (by omega), atIndex j (by omega) (by omega),
        atIndex k (by omega) hkm] using avoids (n := m+1) hi hij hjk hkm (by omega)
  · rintro y ⟨hy, test⟩
    rw [known m hm le_rfl] at hy
    by_contra! low
    have miss (i j k : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ m) :
        (term i : ℤ) * term j - term k ≠ y := by
      have h := test i j k hi hij hjk (by omega)
      simpa only [if_neg (show i ≠ m+1 by omega), if_neg (show j ≠ m+1 by omega),
        if_neg (show k ≠ m+1 by omega), known i hi (by omega),
        known j (by omega) (by omega), known k (by omega) hk] using h
    by_cases small : m ≤ 3
    · interval_cases m
      · have h := test 2 2 2 (by decide) le_rfl le_rfl le_rfl
        norm_num [term] at hy low
        have : y = 2 := by omega
        subst y; norm_num at h
      · norm_num [term] at hy low; omega
      · have h5 := miss 2 2 3 (by decide) le_rfl (by decide) le_rfl
        have h6 := miss 2 2 2 (by decide) le_rfl le_rfl (by decide)
        norm_num [term] at h5 h6 hy low; omega
    · rw [tail (by omega)] at hy low
      by_cases h : y = 3*m-4
      · let p := (m+3)/2
        let q := 3*p-m-2
        have hp : 3 ≤ p := by dsimp [p]; omega
        have hpq : p ≤ q := by dsimp [p,q]; omega
        have hqm : q ≤ m := by dsimp [p,q]; omega
        have bad := miss 2 p q (by decide) (by omega) hpq hqm
        rw [tail hp, tail (hp.trans hpq)] at bad
        change (3 : ℤ) * _ - _ ≠ _ at bad
        dsimp [p,q] at bad; omega
      · let p := (m+6)/3
        let q := 4*p-m-4
        have hp : 3 ≤ p := by dsimp [p]; omega
        have hpq : p ≤ q := by dsimp [p,q]; omega
        have hqm : q ≤ m := by dsimp [p,q]; omega
        have bad := miss 3 p q (by decide) hp hpq hqm
        rw [tail hp, tail (hp.trans hpq)] at bad
        change (4 : ℤ) * _ - _ ≠ _ at bad
        dsimp [p,q] at bad; omega

theorem OMA_result (a : ℕ → ℕ) (h : OMA.S_oeis_a026488.IsA026488 a) :
    ∀ n, 1 ≤ n → a n = term n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases n with _ | m
    · omega
    by_cases hm : m = 0
    · subst m; exact h.1
    · exact next m (by omega) (fun t ht hb => ih t (by omega) ht) h

end Kimberling

theorem OMA.solution : type_of% @OMA.S_oeis_a026488.main := by
  intro a h
  exact ⟨Kimberling.OMA_result a h 2 (by decide),
    fun n hn => (Kimberling.OMA_result a h n (by omega)).trans (Kimberling.tail hn)⟩
