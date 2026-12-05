import FormalConjectures.OEIS.«234246»
import Mathlib.Data.Nat.Sqrt

-- Credit: @perturbedmuffin

/-!
A witness has square root r with r² ≡ 1 modulo phi(n − k). The two immediate
root classes r ≡ ±1 yield the families k = c² phi(n − k) ± 2c. Two such
witnesses suffice. With one such witness, seek an additional root class.
With neither, seek a partner for any witness among the remaining classes.
-/

namespace OMA.R_OeisA234246_conjecture_2_R2

/-- If the two immediate root classes give exactly one witness, another
root class supplies a second witness. -/
def H1 : Prop := ∀ n : ℕ, 49 < n →
  let S := (Finset.Ico 1 n).filter fun k =>
    let m := k * (n - k).totient + 1
    m.sqrt * m.sqrt = m
  let E := S.filter fun k =>
    let t := (n - k).totient
    let r := (k * t + 1).sqrt
    t ∣ r - 1 ∨ t ∣ r + 1
  E.card = 1 → ∃ k ∈ S, k ∉ E

/-- Where the two immediate root classes give no witnesses, every
witness in the remaining classes has a distinct partner. -/
def H2 : Prop := ∀ n : ℕ, 49 < n →
  let S := (Finset.Ico 1 n).filter fun k =>
    let m := k * (n - k).totient + 1
    m.sqrt * m.sqrt = m
  let E := S.filter fun k =>
    let t := (n - k).totient
    let r := (k * t + 1).sqrt
    t ∣ r - 1 ∨ t ∣ r + 1
  E = ∅ → ∀ k ∈ S, ∃ j ∈ S, j ≠ k

lemma square_test (m : ℕ) : (∃ r ≤ m, r * r = m) ↔ m.sqrt * m.sqrt = m :=
  ⟨fun ⟨r, _, hr⟩ => (Nat.exists_mul_self m).mp ⟨r, hr⟩,
    fun h => ⟨m.sqrt, Nat.sqrt_le_self _, h⟩⟩

lemma count_eq_card (n : ℕ) :
    OeisA234246.a n = ((Finset.Ico 1 n).filter fun k =>
      let m := k * (n - k).totient + 1
      m.sqrt * m.sqrt = m).card := by
  unfold OeisA234246.a
  simp_rw [square_test]
  rw [← Finset.sum_filter]
  simp

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
lemma small_cases (n : ℕ) (hn : n ≤ 49) :
    OeisA234246.a n = 1 ↔ n ∈ ({4, 5, 8, 9, 12, 13, 24, 33, 49} : Finset ℕ) := by
  rw [count_eq_card]
  interval_cases n <;> decide +kernel

theorem main : H1 → H2 → type_of% @OeisA234246.conjecture_2 := by
  intro extra partner n
  by_cases hsmall : n ≤ 49
  · exact small_cases n hsmall
  have hlarge : 49 < n := by omega
  have hout : n ∉ ({4, 5, 8, 9, 12, 13, 24, 33, 49} : Finset ℕ) := by
    simp
    omega
  refine ⟨?_, fun h => (hout h).elim⟩
  intro ha
  exfalso
  let S := (Finset.Ico 1 n).filter fun k =>
    let m := k * (n - k).totient + 1
    m.sqrt * m.sqrt = m
  let E := S.filter fun k =>
    let t := (n - k).totient
    let r := (k * t + 1).sqrt
    t ∣ r - 1 ∨ t ∣ r + 1
  have hsub : E ⊆ S := Finset.filter_subset _ _
  have hcard : S.card = 1 := (count_eq_card n).symm.trans ha
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
  have hkS : k ∈ S := by simp [hk]
  have unique (j : ℕ) (hj : j ∈ S) : j = k := by simpa [hk] using hj
  by_cases hkE : k ∈ E
  · have hE : E = {k} := Finset.Subset.antisymm
        (fun j hj => Finset.mem_singleton.mpr (unique j (hsub hj)))
        (Finset.singleton_subset_iff.mpr hkE)
    have hEcard : E.card = 1 := by simp [hE]
    obtain ⟨j, hj, hjE⟩ := extra n hlarge hEcard
    have hjk := unique j hj
    subst j
    exact hjE hkE
  · have hE : E = ∅ := Finset.eq_empty_of_forall_notMem fun j hj =>
      hkE (unique j (hsub hj) ▸ hj)
    obtain ⟨j, hj, hne⟩ := partner n hlarge hE k hkS
    exact hne (unique j hj)

end OMA.R_OeisA234246_conjecture_2_R2
