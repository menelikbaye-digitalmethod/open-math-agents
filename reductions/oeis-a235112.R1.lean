import OMAStatements.S_oeis_a235112
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Nat
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/- MatulaSize.lean -/
section
open Finset OMA.S_oeis_a235112

namespace A235112

theorem counting_nth_prime (k : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime k) = k + 1 := by
  rw [Nat.primeCounting_eq_primeCounting'_succ]
  change Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) = k + 1
  rw [Nat.count_succ, if_pos (Nat.prime_nth_prime k)]
  exact congrArg (· + 1) (Nat.primeCounting'_nth_eq k)

theorem prime_counting_left_inverse {p : ℕ} (hp : p.Prime) : prime (Nat.primeCounting p) = p := by
  have hr := Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime
  have hpr : p ∈ Set.range (Nat.nth Nat.Prime) := by rw [hr]; exact hp
  obtain ⟨k, rfl⟩ := hpr
  simp [prime, counting_nth_prime]

theorem counting_prime_bounds {p : ℕ} (hp : p.Prime) : 0 < Nat.primeCounting p ∧ Nat.primeCounting p < p := by
  have hr := Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime
  have hpr : p ∈ Set.range (Nat.nth Nat.Prime) := by rw [hr]; exact hp
  obtain ⟨k, rfl⟩ := hpr
  rw [counting_nth_prime]
  have hh := Nat.add_two_le_nth_prime k
  omega

theorem prime_positive (m : ℕ) : Nat.Prime (prime m) := Nat.prime_nth_prime (m - 1)

theorem counting_prime {m : ℕ} (hm : 0 < m) : Nat.primeCounting (prime m) = m := by
  rw [prime, counting_nth_prime]
  omega

theorem fuel_stable (m : ℕ) (hm : 0 < m) (f : ℕ) (hf : m ≤ f) : Vf f m = V m := by
  induction m using Nat.strong_induction_on generalizing f with
  | h m ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases f with
      | zero => omega
      | succ f =>
        change 1 + (∑ p ∈ (m + 1).primeFactors, (m + 1).factorization p * Vf f (Nat.primeCounting p)) =
          1 + ∑ p ∈ (m + 1).primeFactors, (m + 1).factorization p * Vf m (Nat.primeCounting p)
        congr 1
        apply sum_congr rfl
        intro p hp
        obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
        have hpm := Nat.le_of_dvd hm hd
        obtain ⟨hc0, hc⟩ := counting_prime_bounds hp'
        have hc' : Nat.primeCounting p < m.succ := hc.trans_le hpm
        rw [ih (Nat.primeCounting p) hc' hc0 f (by omega),
          ih (Nat.primeCounting p) hc' hc0 m (by omega)]



theorem value_eq (m : ℕ) (hm : 0 < m) : V m = 1 + (fun m : ℕ ↦ m.factorization.sum fun p k ↦ k * OMA.S_oeis_a235112.V (Nat.primeCounting p)) m := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [Finsupp.sum, Nat.support_factorization]
    change 1 + (∑ p ∈ (m + 1).primeFactors, (m + 1).factorization p * Vf m (Nat.primeCounting p)) = _
    congr 1
    apply sum_congr rfl
    intro p hp
    obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpm := Nat.le_of_dvd hm hd
    obtain ⟨hc0, hc⟩ := counting_prime_bounds hp'
    rw [fuel_stable (Nat.primeCounting p) hc0 m (by omega)]

theorem value_positive {m : ℕ} (hm : 0 < m) : 0 < V m := by
  rw [value_eq m hm]
  omega

theorem value_one : V 1 = 1 := by
  rw [value_eq 1 (by decide)]
  simp [Finsupp.sum]

theorem value_mul_add_one {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    V (m * n) + 1 = V m + V n := by
  rw [value_eq (m * n) (Nat.mul_pos hm hn), value_eq m hm, value_eq n hn]
  have hsum : (fun m : ℕ ↦ m.factorization.sum fun p k ↦ k * OMA.S_oeis_a235112.V (Nat.primeCounting p)) (m * n) = (fun m : ℕ ↦ m.factorization.sum fun p k ↦ k * OMA.S_oeis_a235112.V (Nat.primeCounting p)) m + (fun m : ℕ ↦ m.factorization.sum fun p k ↦ k * OMA.S_oeis_a235112.V (Nat.primeCounting p)) n := by
    dsimp only
    rw [Nat.factorization_mul hm.ne' hn.ne', Finsupp.sum_add_index']
    · intro p
      simp
    · intro p a b
      exact Nat.add_mul a b (V (Nat.primeCounting p))
  omega

theorem value_prime {m : ℕ} (hm : 0 < m) : V (prime m) = 1 + V m := by
  rw [value_eq (prime m) (prime_positive m).pos]
  change 1 + (prime m).factorization.sum (fun p k ↦ k * V (Nat.primeCounting p)) = _
  rw [(prime_positive m).factorization,
    Finsupp.sum_single_index, counting_prime hm, one_mul]
  exact zero_mul _

theorem branch_size_lt {m p : ℕ} (hm : 0 < m) (hp : p ∈ m.primeFactors) :
    V (Nat.primeCounting p) < V m := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hfactor := hp'.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hinequality := Finset.single_le_sum (s := m.primeFactors)
    (f := fun q ↦ m.factorization q * V (Nat.primeCounting q)) (fun _ _ ↦ Nat.zero_le _) hp
  have hinequality' : V (Nat.primeCounting p) ≤ m.factorization p * V (Nat.primeCounting p) := by
    nth_rw 1 [← one_mul (V (Nat.primeCounting p))]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hfactor)
  rw [value_eq m hm]
  change V (Nat.primeCounting p) < 1 + ∑ q ∈ m.primeFactors, m.factorization q * V (Nat.primeCounting q)
  omega

end A235112
end

/- ArithmeticCentroid.lean -/
section
open Finset OMA.S_oeis_a235112

namespace A235112



theorem exists_centroid_from (m : ℕ) (hm : 0 < m) :
    ∃ w : ℕ, 0 < w ∧ Relation.ReflTransGen Step m w ∧ V w = V m ∧
      ∀ p ∈ w.primeFactors, V (Nat.primeCounting p) ≤ V m / 2 := by
  have go (B : ℕ) : ∀ m : ℕ, 0 < m → (fun m : ℕ ↦ m.primeFactors.sup fun p ↦ OMA.S_oeis_a235112.V (Nat.primeCounting p)) m ≤ B →
      ∃ w : ℕ, 0 < w ∧ Relation.ReflTransGen Step m w ∧ V w = V m ∧
        ∀ p ∈ w.primeFactors, V (Nat.primeCounting p) ≤ V m / 2 := by
    induction B using Nat.strong_induction_on with
    | h B ih =>
      intro m hm hB
      by_cases hcent : ∀ p ∈ m.primeFactors, V (Nat.primeCounting p) ≤ V m / 2
      · exact ⟨m, hm, .refl, rfl, hcent⟩
      push Not at hcent
      obtain ⟨p, hp, hheavy⟩ := hcent
      have hp' := Nat.prime_of_mem_primeFactors hp
      let c := Nat.primeCounting p
      have hc0 : 0 < c := (counting_prime_bounds hp').1
      have hcp : prime c = p := prime_counting_left_inverse hp'
      obtain ⟨r, hfac⟩ := Nat.dvd_of_mem_primeFactors hp
      have hr0 : 0 < r := by
        by_contra! hr
        have : r = 0 := by omega
        subst r
        simp at hfac
        omega
      let w := c * prime r
      have hw0 : 0 < w := Nat.mul_pos hc0 (prime_positive r).pos
      have hmfac : m = prime c * r := by simpa only [hcp] using hfac
      have hstep : Step m w := ⟨c, r, by omega, by omega, hmfac, rfl⟩
      have hvm : V m = V c + V r := by
        have h := value_mul_add_one (prime_positive c).pos hr0
        rw [← hmfac, value_prime hc0] at h
        omega
      have hvw : V w = V c + V r := by
        have h := value_mul_add_one hc0 (prime_positive r).pos
        rw [value_prime hr0] at h
        change V w + 1 = V c + (1 + V r) at h
        omega
      have hsmallr : V r < V c := by
        change V m / 2 < V c at hheavy
        omega
      have hall (q : ℕ) (hq : q ∈ w.primeFactors) : V (Nat.primeCounting q) < V c := by
        obtain ⟨hq', hdiv, _⟩ := Nat.mem_primeFactors.mp hq
        change q ∣ c * prime r at hdiv
        rcases hq'.dvd_mul.mp hdiv with h | h
        · exact branch_size_lt hc0 (hq'.mem_primeFactors h hc0.ne')
        · have heq := (Nat.prime_dvd_prime_iff_eq hq' (prime_positive r)).mp h
          rwa [heq, counting_prime hr0]
      have hmaxw : (fun m : ℕ ↦ m.primeFactors.sup fun p ↦ OMA.S_oeis_a235112.V (Nat.primeCounting p)) w ≤ V c - 1 := by
        apply Finset.sup_le_iff.mpr
        intro q hq
        have := hall q hq
        omega
      have hmaxm : V c ≤ (fun m : ℕ ↦ m.primeFactors.sup fun p ↦ OMA.S_oeis_a235112.V (Nat.primeCounting p)) m :=
        Finset.le_sup (f := fun q ↦ V (Nat.primeCounting q)) hp
      have hB' : (fun m : ℕ ↦ m.primeFactors.sup fun p ↦ OMA.S_oeis_a235112.V (Nat.primeCounting p)) w < B := by
        have := value_positive hc0
        omega
      obtain ⟨v, hv0, hv, hsize, hbalanced⟩ := ih ((fun m : ℕ ↦ m.primeFactors.sup fun p ↦ OMA.S_oeis_a235112.V (Nat.primeCounting p)) w) hB' w hw0 le_rfl
      have hequal : V w = V m := hvw.trans hvm.symm
      exact ⟨v, hv0, .head hstep hv, hsize.trans hequal, hequal ▸ hbalanced⟩
  exact go ((fun m : ℕ ↦ m.primeFactors.sup fun p ↦ OMA.S_oeis_a235112.V (Nat.primeCounting p)) m) m hm le_rfl

end A235112
end

/- LogConvexCap.lean -/
section
namespace A235112

variable {u : ℕ → ℕ}

/- Moving one unit from the smaller index to the larger does not decrease the product. -/


theorem shift_units (hu : (fun u : ℕ → ℕ ↦ ∀ a b : ℕ, 0 < a → a ≤ b → u a * u b ≤ u (a - 1) * u (b + 1)) u) {a b : ℕ} (hab : a ≤ b) (k : ℕ) (hk : k ≤ a) :
    u a * u b ≤ u (a - k) * u (b + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkle : k ≤ a := by omega
    have hpos : 0 < a - k := by omega
    have horder : a - k ≤ b + k := by omega
    have h := hu (a - k) (b + k) hpos horder
    exact (ih hkle).trans (by simpa [Nat.sub_sub, Nat.add_assoc, Nat.succ_eq_add_one] using h)

theorem combine_under_cap (hu : (fun u : ℕ → ℕ ↦ ∀ a b : ℕ, 0 < a → a ≤ b → u a * u b ≤ u (a - 1) * u (b + 1)) u) {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) :
    u a * u b ≤ u (min M (a + b)) * u (a + b - M) := by
  wlog hab : a ≤ b generalizing a b
  · rw [Nat.mul_comm (u a) (u b), Nat.add_comm a b]
    exact this hb ha (by omega)
  by_cases hsum : a + b ≤ M
  · have h := shift_units hu hab a le_rfl
    simpa only [Nat.sub_self, Nat.add_comm b a, Nat.mul_comm (u 0), min_eq_right hsum,
      Nat.sub_eq_zero_of_le hsum] using h
  · have hk : M - b ≤ a := by omega
    have h := shift_units hu hab (M - b) hk
    have hleft : a - (M - b) = a + b - M := by omega
    have hright : b + (M - b) = M := by omega
    simpa only [hleft, hright, min_eq_left (by omega : M ≤ a + b), Nat.mul_comm] using h

theorem product_under_cap (hu : (fun u : ℕ → ℕ ↦ ∀ a b : ℕ, 0 < a → a ≤ b → u a * u b ≤ u (a - 1) * u (b + 1)) u) (hu0 : u 0 = 1)
    (M : ℕ) (xs : List ℕ) (hcap : ∀ x ∈ xs, x ≤ M) (hsum : xs.sum ≤ 2 * M) :
    (xs.map u).prod ≤ u (min M xs.sum) * u (xs.sum - M) := by
  induction xs with
  | nil => simp [hu0]
  | cons a xs ih =>
    have ha := hcap a (by simp)
    have hxs (x : ℕ) (hx : x ∈ xs) := hcap x (by simp [hx])
    have htotal : a + xs.sum ≤ 2 * M := by simpa only [List.sum_cons] using hsum
    have hxsum : xs.sum ≤ 2 * M := by omega
    have hip := ih hxs hxsum
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine (Nat.mul_le_mul_left (u a) hip).trans ?_
    by_cases hs : xs.sum ≤ M
    · rw [min_eq_right hs, Nat.sub_eq_zero_of_le hs, hu0, Nat.mul_one]
      exact combine_under_cap hu ha hs
    · have ht : M ≤ xs.sum := by omega
      have ht' : M ≤ a + xs.sum := by omega
      have hf : a + (xs.sum - M) = a + xs.sum - M := by omega
      have hf' : a + (xs.sum - M) ≤ M := by omega
      have hc := combine_under_cap hu ha (show xs.sum - M ≤ M by omega)
      rw [min_eq_right hf', Nat.sub_eq_zero_of_le hf', hu0, Nat.mul_one, hf] at hc
      rw [min_eq_left ht, min_eq_left ht', Nat.mul_left_comm]
      exact Nat.mul_le_mul_left (u M) hc

end A235112
end

/- MatulaUpper.lean -/
section
open Finset OMA.S_oeis_a235112

namespace A235112

theorem prime_mono : Monotone prime := by
  intro a b hab
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.sub_le_sub_right hab 1)

theorem factor_branch_list (u : ℕ → ℕ) (m : ℕ) (hm : 0 < m)
    (hweights : ∀ p ∈ m.primeFactors, p ≤ u (V (Nat.primeCounting p))) :
    ∃ xs : List ℕ, xs.sum + 1 = V m ∧
      (∀ x ∈ xs, ∃ p ∈ m.primeFactors, x = V (Nat.primeCounting p)) ∧
      m ≤ (xs.map u).prod := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · subst m
      exact ⟨[], by simp [value_one], by simp, by simp⟩
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd h1
    have hp' : p ∈ m.primeFactors := hp.mem_primeFactors hpm hm.ne'
    obtain ⟨r, hr⟩ := hpm
    have hr0 : 0 < r := by
      by_contra! h
      have : r = 0 := by omega
      subst r
      simp at hr
      omega
    have hlt : r < m := by
      have h := Nat.mul_lt_mul_of_pos_right hp.one_lt hr0
      rwa [one_mul, ← hr] at h
    have hsubset (q : ℕ) (hq : q ∈ r.primeFactors) : q ∈ m.primeFactors := by
      obtain ⟨hq', hdiv, _⟩ := Nat.mem_primeFactors.mp hq
      exact hq'.mem_primeFactors (by rw [hr]; exact dvd_mul_of_dvd_right hdiv p) hm.ne'
    obtain ⟨xs, hs, hall, hprod⟩ := ih r hlt hr0 (fun q hq ↦ hweights q (hsubset q hq))
    refine ⟨V (Nat.primeCounting p) :: xs, ?_, ?_, ?_⟩
    · have h := value_mul_add_one hp.pos hr0
      rw [← hr, ← prime_counting_left_inverse hp, value_prime (counting_prime_bounds hp).1] at h
      simp only [List.sum_cons]
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with h | h
      · exact ⟨p, hp', h⟩
      · obtain ⟨q, hq, hq'⟩ := hall x h
        exact ⟨q, hsubset q hq, hq'⟩
    · rw [hr, List.map_cons, List.prod_cons]
      exact Nat.mul_le_mul (hweights p hp') hprod

theorem rooted_majorant (u : ℕ → ℕ) (hu : (fun u : ℕ → ℕ ↦ ∀ a b : ℕ, 0 < a → a ≤ b → u a * u b ≤ u (a - 1) * u (b + 1)) u) (hu0 : u 0 = 1)
    (hsucc : ∀ s : ℕ, 0 < s → prime (u (s - 1)) ≤ u s) (m : ℕ) (hm : 0 < m) :
    m ≤ u (V m - 1) := by
  have go (s : ℕ) : ∀ m : ℕ, 0 < m → V m = s → m ≤ u (s - 1) := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro m hm hs
      have hweights (p : ℕ) (hp : p ∈ m.primeFactors) : p ≤ u (V (Nat.primeCounting p)) := by
        have hp' := Nat.prime_of_mem_primeFactors hp
        let c := Nat.primeCounting p
        have hc := (counting_prime_bounds hp').1
        have hc' : V c < s := (branch_size_lt hm hp).trans_le hs.le
        have hmajor := ih (V c) hc' c hc rfl
        calc
          p = prime c := (prime_counting_left_inverse hp').symm
          _ ≤ _ := (prime_mono hmajor).trans (hsucc (V c) (value_positive hc))
      obtain ⟨xs, hs', _, hprod⟩ := factor_branch_list u m hm hweights
      have h := product_under_cap hu hu0 xs.sum xs
        (fun x hx ↦ List.le_sum_of_mem hx) (by omega)
      have hsum : xs.sum = s - 1 := by omega
      rw [← hsum]
      exact hprod.trans (by simpa [hu0] using h)
  exact go (V m) m hm rfl

theorem mIndex_upper (u : ℕ → ℕ) (hu : (fun u : ℕ → ℕ ↦ ∀ a b : ℕ, 0 < a → a ≤ b → u a * u b ≤ u (a - 1) * u (b + 1)) u) (hu0 : u 0 = 1)
    (hsucc : ∀ s : ℕ, 0 < s → prime (u (s - 1)) ≤ u s) (m : ℕ) (hm : 0 < m) :
    MIndex m ≤ u (V m / 2) * u ((V m - 1) / 2) := by
  obtain ⟨w, hw, hr, hsize, hcent⟩ := exists_centroid_from m hm
  have hweights (p : ℕ) (hp : p ∈ w.primeFactors) : p ≤ u (V (Nat.primeCounting p)) := by
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hc := (counting_prime_bounds hp').1
    have hmajor := rooted_majorant u hu hu0 hsucc (Nat.primeCounting p) hc
    calc
      p = prime (Nat.primeCounting p) := (prime_counting_left_inverse hp').symm
      _ ≤ _ := (prime_mono hmajor).trans (hsucc _ (value_positive hc))
  obtain ⟨xs, hs, hall, hprod⟩ := factor_branch_list u w hw hweights
  have hle (x : ℕ) (hx : x ∈ xs) : x ≤ V m / 2 := by
    obtain ⟨p, hp, hp'⟩ := hall x hx
    exact hp' ▸ hcent p hp
  have hcap : xs.sum ≤ 2 * (V m / 2) := by omega
  have hsum : xs.sum - V m / 2 = (V m - 1) / 2 := by omega
  have hsmin : min (V m / 2) xs.sum = V m / 2 := min_eq_left (by omega)
  have h := product_under_cap hu hu0 (V m / 2) xs hle hcap
  rw [hsmin, hsum] at h
  exact (Nat.sInf_le hr).trans (hprod.trans h)

end A235112
end

/- A235112Reroot.lean -/
section
namespace A235112Reroot

open OMA.S_oeis_a235112

/- The (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) of one end of the path after extending it by i edges. -/


theorem weight_zero : (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) 0 = 8 := rfl

theorem weight_succ (i : ℕ) : (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (i + 1) = prime ((fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i) := rfl

private theorem prime_isPrime (i : ℕ) : (prime i).Prime :=
  Nat.prime_nth_prime (i - 1)

private theorem prime_one : prime 1 = 2 := by
  exact Nat.nth_prime_zero_eq_two

private theorem prime_injective_of_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : prime a = prime b) : a = b := by
  have h' : a - 1 = b - 1 := Nat.nth_injective Nat.infinite_setOfPred_prime h
  omega

private theorem prime_strictMonoOn : StrictMonoOn prime {n : ℕ | 0 < n} := by
  intro a ha b hb hab
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (show a - 1 < b - 1 by
    change 0 < a at ha
    omega)

theorem weight_pos (i : ℕ) : 0 < (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i := by
  cases i with
  | zero => rw [weight_zero]; decide
  | succ i => rw [weight_succ]; exact (prime_isPrime _).pos

theorem weight_ge_eight (i : ℕ) : 8 ≤ (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i := by
  induction i with
  | zero => exact weight_zero.ge
  | succ i ih =>
    rw [weight_succ]
    have h := Nat.add_two_le_nth_prime ((fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i - 1)
    change (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i - 1 + 2 ≤ prime ((fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i) at h
    omega

private theorem prime_five : prime 5 = 11 := by
  have hcount : Nat.count Nat.Prime 11 = 4 := by decide
  have h := Nat.nth_count (p := Nat.Prime) (n := 11) (by decide)
  rw [hcount] at h
  exact h

/- Beyond 7 the odd primes skip at least one additional odd integer. -/
theorem two_mul_le_prime {n : ℕ} (hn : 5 ≤ n) : 2 * n ≤ prime n := by
  induction n, hn using Nat.le_induction with
  | base => rw [prime_five]; decide
  | succ n hn ih =>
    have hlt : prime n < prime (n + 1) :=
      prime_strictMonoOn (show 0 < n by omega) (show 0 < n + 1 by omega) (by omega)
    have ho := (prime_isPrime n).odd_of_ne_two (by omega)
    have ho' := (prime_isPrime (n + 1)).odd_of_ne_two (by omega)
    obtain ⟨a, ha⟩ := ho
    obtain ⟨b, hb⟩ := ho'
    omega

/- All root labels of the double broom with path length L. At L = 0 this is the six-leaf star. -/


private theorem step_through_left_factor {L i c r : ℕ} (hi : i ≤ L) (hc : 0 < c)
    (hd : prime c ∣ (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i)
    (hm : (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - i) = prime c * r) :
    (fun L m : ℕ ↦ (∃ i ≤ L, m = (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - i)) ∨ m = OMA.S_oeis_a235112.prime (4 * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) L)) L (c * prime r) := by
  cases i with
  | zero =>
    have hpow : prime c ∣ (2 : ℕ) ^ 3 := by
      simpa only [weight_zero, show (2 : ℕ) ^ 3 = 8 by decide] using hd
    have htwo : prime c ∣ 2 := (prime_isPrime c).dvd_of_dvd_pow hpow
    have hq := (Nat.prime_dvd_prime_iff_eq (prime_isPrime c) Nat.prime_two).mp htwo
    have hc1 : c = 1 := prime_injective_of_pos hc (by decide) (hq.trans prime_one.symm)
    have hr : r = 4 * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) L := by
      rw [weight_zero, Nat.sub_zero, hq] at hm
      apply Nat.mul_left_cancel (by decide : 0 < 2)
      calc
        2 * r = 8 * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) L := hm.symm
        _ = 2 * (4 * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) L) := by ring
    exact Or.inr (by rw [hc1, hr, Nat.one_mul])
  | succ i =>
    rw [weight_succ] at hd hm
    have hq := (Nat.prime_dvd_prime_iff_eq (prime_isPrime c) (prime_isPrime ((fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i))).mp hd
    have hc' := prime_injective_of_pos hc (weight_pos i) hq
    have hr : r = (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - (i + 1)) := by
      rw [hq] at hm
      exact Nat.mul_left_cancel (prime_isPrime ((fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i)).pos hm.symm
    refine Or.inl ⟨i, by omega, ?_⟩
    have hidx : L - i = (L - (i + 1)) + 1 := by omega
    rw [hc', hr, hidx, weight_succ]

theorem rootLabel_step {L m m' : ℕ} (hm : (fun L m : ℕ ↦ (∃ i ≤ L, m = (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - i)) ∨ m = OMA.S_oeis_a235112.prime (4 * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) L)) L m) (hs : Step m m') :
    (fun L m : ℕ ↦ (∃ i ≤ L, m = (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - i)) ∨ m = OMA.S_oeis_a235112.prime (4 * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) L)) L m' := by
  obtain ⟨c, r, hc, hr, he, rfl⟩ := hs
  rcases hm with ⟨i, hi, rfl⟩ | rfl
  · have hd : prime c ∣ (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - i) := ⟨r, he⟩
    rcases (prime_isPrime c).dvd_mul.mp hd with hleft | hright
    · exact step_through_left_factor hi hc hleft he
    · have hflip : L - (L - i) = i := by omega
      refine step_through_left_factor (show L - i ≤ L by omega) hc hright ?_
      rw [hflip, Nat.mul_comm ((fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - i)) ((fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i), he]
  · have hd : prime c ∣ prime (4 * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) L) := ⟨r, he⟩
    have hq := (Nat.prime_dvd_prime_iff_eq (prime_isPrime c)
      (prime_isPrime (4 * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) L))).mp hd
    have hc' := prime_injective_of_pos hc (by have := weight_pos L; positivity) hq
    have hr' : r = 1 := by
      rw [hq] at he
      apply Nat.mul_left_cancel (prime_isPrime (4 * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) L)).pos
      simpa only [Nat.mul_one] using he.symm
    exact Or.inl ⟨0, Nat.zero_le _, by
      rw [hc', hr', prime_one, weight_zero, Nat.sub_zero]
      ring⟩

theorem rootLabel_reachable {L m m' : ℕ} (hm : (fun L m : ℕ ↦ (∃ i ≤ L, m = (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - i)) ∨ m = OMA.S_oeis_a235112.prime (4 * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) L)) L m)
    (h : Relation.ReflTransGen Step m m') : (fun L m : ℕ ↦ (∃ i ≤ L, m = (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - i)) ∨ m = OMA.S_oeis_a235112.prime (4 * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) L)) L m' := by
  induction h with
  | refl => exact hm
  | tail _ hs ih => exact rootLabel_step ih hs

/- Every label in the family represents a tree on L + 7 vertices. -/
theorem rootLabel_size
    (h_one : V 1 = 1)
    (h_mul : ∀ {a b : ℕ}, 0 < a → 0 < b → V (a * b) + 1 = V a + V b)
    (h_prime : ∀ {a : ℕ}, 0 < a → V (prime a) = V a + 1)
    {L m : ℕ} (hm : (fun L m : ℕ ↦ (∃ i ≤ L, m = (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - i)) ∨ m = OMA.S_oeis_a235112.prime (4 * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) L)) L m) : 0 < m ∧ V m = L + 7 := by
  have h2 : V 2 = 2 := by
    calc
      V 2 = V (prime 1) := congrArg V prime_one.symm
      _ = 2 := by rw [h_prime (by decide : 0 < 1), h_one]
  have h4 : V 4 = 3 := by
    have h := h_mul (by decide : 0 < 2) (by decide : 0 < 2)
    change V 4 + 1 = V 2 + V 2 at h
    omega
  have h8 : V 8 = 4 := by
    have h := h_mul (by decide : 0 < 2) (by decide : 0 < 4)
    change V 8 + 1 = V 2 + V 4 at h
    omega
  have hw (i : ℕ) : V ((fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i) = i + 4 := by
    induction i with
    | zero => simpa only [weight_zero, Nat.zero_add] using h8
    | succ i ih =>
      rw [weight_succ, h_prime (weight_pos i), ih]
  rcases hm with ⟨i, hi, rfl⟩ | rfl
  · refine ⟨Nat.mul_pos (weight_pos i) (weight_pos (L - i)), ?_⟩
    have h := h_mul (weight_pos i) (weight_pos (L - i))
    rw [hw i, hw (L - i)] at h
    omega
  · have hp : 0 < 4 * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) L := Nat.mul_pos (by decide) (weight_pos L)
    refine ⟨(prime_isPrime _).pos, ?_⟩
    rw [h_prime hp]
    have h := h_mul (by decide : 0 < 4) (weight_pos L)
    rw [h4, hw L] at h
    omega

/- The index of a central backbone root. -/


theorem centralLabel_isRoot (L : ℕ) : (fun L m : ℕ ↦ (∃ i ≤ L, m = (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - i)) ∨ m = OMA.S_oeis_a235112.prime (4 * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) L)) L ((fun L : ℕ ↦ (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L / 2) * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - L / 2)) L) :=
  Or.inl ⟨L / 2, Nat.div_le_self _ _, rfl⟩

theorem centralLabel_eq (L : ℕ) : (fun L : ℕ ↦ (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L / 2) * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - L / 2)) L = A235120 (L + 1) := by
  dsimp only [A235120]
  split
  · rename_i hodd
    have hleft : L / 2 + 1 = (L + 1 + 1) / 2 := by omega
    have hright : L - L / 2 + 1 = (L + 1 + 1) / 2 := by omega
    rw [hleft, hright, pow_two]
  · rename_i hodd
    have hleft : L / 2 + 1 = (L + 1) / 2 := by omega
    have hright : L - L / 2 + 1 = (L + 1) / 2 + 1 := by omega
    rw [hleft, hright]

/- A generic product exchange bounds every rooted label from below by the central label. -/
theorem centralLabel_le_rootLabel
    (h_shift : ∀ a b k : ℕ, a ≤ b → k ≤ a →
      (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) a * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) b ≤ (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (a - k) * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (b + k))
    {L m : ℕ} (hm : (fun L m : ℕ ↦ (∃ i ≤ L, m = (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - i)) ∨ m = OMA.S_oeis_a235112.prime (4 * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) L)) L m) : (fun L : ℕ ↦ (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L / 2) * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - L / 2)) L ≤ m := by
  have hsmall (i : ℕ) (hi : i ≤ L / 2) :
      (fun L : ℕ ↦ (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L / 2) * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - L / 2)) L ≤ (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - i) := by
    have h := h_shift (L / 2) (L - L / 2) (L / 2 - i) (by omega) (by omega)
    have hleft : L / 2 - (L / 2 - i) = i := by omega
    have hright : L - L / 2 + (L / 2 - i) = L - i := by omega
    simpa only [hleft, hright] using h
  rcases hm with ⟨i, hi, rfl⟩ | rfl
  · by_cases h : i ≤ L / 2
    · exact hsmall i h
    · have hflip := hsmall (L - i) (by omega)
      have hidx : L - (L - i) = i := by omega
      rwa [hidx, Nat.mul_comm ((fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - i)) ((fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i)] at hflip
  · have hleaf := two_mul_le_prime (n := 4 * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) L) (by have := weight_ge_eight L; omega)
    have hend := hsmall 0 (Nat.zero_le _)
    rw [Nat.sub_zero, weight_zero] at hend
    rw [← Nat.mul_assoc, show (2 : ℕ) * 4 = 8 by decide] at hleaf
    exact hend.trans hleaf

theorem lowerBound
    (h_one : V 1 = 1)
    (h_mul : ∀ {a b : ℕ}, 0 < a → 0 < b → V (a * b) + 1 = V a + V b)
    (h_prime : ∀ {a : ℕ}, 0 < a → V (prime a) = V a + 1)
    (h_shift : ∀ a b k : ℕ, a ≤ b → k ≤ a →
      (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) a * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) b ≤ (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (a - k) * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (b + k))
    (n : ℕ) (hn : 7 ≤ n)
    (h_bounded : BddAbove (MIndex '' {m : ℕ | 1 ≤ m ∧ V m = n})) :
    A235120 (n - 6) ≤ a n := by
  let L := n - 7
  let m := (fun L : ℕ ↦ (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L / 2) * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - L / 2)) L
  have hm := centralLabel_isRoot L
  have hsize := rootLabel_size h_one h_mul h_prime hm
  have hmin : m ≤ MIndex m := by
    unfold MIndex
    apply le_csInf ⟨m, Relation.ReflTransGen.refl⟩
    intro m' hm'
    exact centralLabel_le_rootLabel h_shift (rootLabel_reachable hm hm')
  have hnsize : V m = n := by
    change V ((fun L : ℕ ↦ (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L / 2) * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - L / 2)) L) = n
    rw [hsize.2]
    dsimp [L]
    omega
  have ha : MIndex m ≤ a n := by
    unfold a
    exact le_csSup h_bounded ⟨m, ⟨hsize.1, hnsize⟩, rfl⟩
  have hidx : n - 6 = L + 1 := by dsimp [L]; omega
  rw [hidx, ← centralLabel_eq]
  exact hmin.trans ha

end A235112Reroot
end

/- A235112PrimeRatio.lean -/
section
namespace A235112PrimeRatio

open OMA.S_oeis_a235112 A235112Reroot

/- Rosser's lower bound for the one-indexed primes, restricted to the indices needed here. -/


/- Rosser–Schoenfeld (3.13), with the exact lower cutoff used in the paper. -/


theorem prime_ratio_cross (hlower : (∀ n : ℕ, 6 ≤ n → (n : ℝ) * Real.log n < (OMA.S_oeis_a235112.prime n : ℝ))) (hupper : (∀ n : ℕ, 6 ≤ n → (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log n + Real.log (Real.log n))))
    {n : ℕ} (hn : 6 ≤ n) : prime n * prime n ≤ n * prime (prime n) := by
  have hnp : 6 ≤ prime n := by
    have h := Nat.add_two_le_nth_prime (n - 1)
    change n - 1 + 2 ≤ prime n at h
    omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hpr : (0 : ℝ) < prime n := by exact_mod_cast (show 0 < prime n by omega)
  have hlogn := Real.log_pos hn1
  have hlogp := Real.log_lt_log (mul_pos hnr hlogn) (hlower n hn)
  rw [Real.log_mul hnr.ne' hlogn.ne'] at hlogp
  have h1 : (prime n : ℝ) / n < Real.log n + Real.log (Real.log n) :=
    (div_lt_iff₀ hnr).2 (by simpa only [mul_comm] using hupper n hn)
  have h2 : Real.log (prime n) < (prime (prime n) : ℝ) / (prime n : ℝ) :=
    (lt_div_iff₀ hpr).2 (by simpa only [mul_comm] using hlower (prime n) hnp)
  have h3 := (div_lt_div_iff₀ hnr hpr).1 (h1.trans (hlogp.trans h2))
  have h4 : (prime n : ℝ) * (prime n : ℝ) ≤ (n : ℝ) * (prime (prime n) : ℝ) :=
    le_of_lt (by simpa only [mul_comm] using h3)
  exact_mod_cast h4

private theorem prime_eight : prime 8 = 19 := by
  have hcount : Nat.count Nat.Prime 19 = 7 := by decide
  have h := Nat.nth_count (p := Nat.Prime) (n := 19) (by decide)
  rw [hcount] at h
  exact h

private theorem prime_nineteen : prime 19 = 67 := by
  have hcount : Nat.count Nat.Prime 67 = 18 := by decide
  have h := Nat.nth_count (p := Nat.Prime) (n := 67) (by decide)
  rw [hcount] at h
  exact h

theorem weight_one : (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) 1 = 19 := by
  change prime ((fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) 0) = 19
  rw [weight_zero, prime_eight]

theorem weight_two : (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) 2 = 67 := by
  change prime ((fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) 1) = 67
  rw [weight_one, prime_nineteen]

/- Nondecreasing successive ratios of a positive natural sequence, with denominators cleared. -/


theorem weight_adjacentRatio (hlower : (∀ n : ℕ, 6 ≤ n → (n : ℝ) * Real.log n < (OMA.S_oeis_a235112.prime n : ℝ))) (hupper : (∀ n : ℕ, 6 ≤ n → (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log n + Real.log (Real.log n)))) :
    (fun u : ℕ → ℕ ↦ ∀ i : ℕ, u (i + 1) * u (i + 1) ≤ u i * u (i + 2)) (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) := by
  intro i
  have h : 6 ≤ (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i := (by decide : 6 ≤ 8).trans (weight_ge_eight i)
  have h' : (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (i + 2) = prime (prime ((fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i)) := by
    calc
      (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (i + 2) = prime ((fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (i + 1)) := weight_succ (i + 1)
      _ = prime (prime ((fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i)) := congrArg prime (weight_succ i)
  rw [h', weight_succ i]
  exact prime_ratio_cross hlower hupper h

/- The majorant of the maximal prime contribution at each positive branch size. -/


theorem U_zero : (fun s : ℕ ↦ match s with | 0 => 1 | 1 => 2 | 2 => 4 | i + 3 => (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i) 0 = 1 := rfl
theorem U_one : (fun s : ℕ ↦ match s with | 0 => 1 | 1 => 2 | 2 => 4 | i + 3 => (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i) 1 = 2 := rfl
theorem U_two : (fun s : ℕ ↦ match s with | 0 => 1 | 1 => 2 | 2 => 4 | i + 3 => (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i) 2 = 4 := rfl
theorem U_add_three (i : ℕ) : (fun s : ℕ ↦ match s with | 0 => 1 | 1 => 2 | 2 => 4 | i + 3 => (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i) (i + 3) = (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i := rfl

theorem U_pos (i : ℕ) : 0 < (fun s : ℕ ↦ match s with | 0 => 1 | 1 => 2 | 2 => 4 | i + 3 => (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i) i := by
  rcases i with _ | _ | _ | i
  · rw [U_zero]; decide
  · rw [U_one]; decide
  · rw [U_two]; decide
  · exact weight_pos i

theorem U_adjacentRatio (hweight : (fun u : ℕ → ℕ ↦ ∀ i : ℕ, u (i + 1) * u (i + 1) ≤ u i * u (i + 2)) (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1))) : (fun u : ℕ → ℕ ↦ ∀ i : ℕ, u (i + 1) * u (i + 1) ≤ u i * u (i + 2)) (fun s : ℕ ↦ match s with | 0 => 1 | 1 => 2 | 2 => 4 | i + 3 => (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i) := by
  intro i
  rcases i with _ | _ | _ | i
  · rw [U_one, U_zero, U_two]
  · change 4 * 4 ≤ 2 * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) 0
    rw [weight_zero]
  · change (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) 0 * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) 0 ≤ 4 * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) 1
    rw [weight_zero, weight_one]; decide
  · exact hweight i

theorem ratio_cross_of_adjacent {u : ℕ → ℕ} (hu : ∀ i, 0 < u i)
    (hadj : (fun u : ℕ → ℕ ↦ ∀ i : ℕ, u (i + 1) * u (i + 1) ≤ u i * u (i + 2)) u) (i j : ℕ) (hij : i ≤ j) :
    u (i + 1) * u j ≤ u i * u (j + 1) := by
  induction j, hij using Nat.le_induction with
  | base => rw [Nat.mul_comm (u (i + 1)) (u i)]
  | succ j _ ih =>
    have h1 := Nat.mul_le_mul_right (u (j + 1)) ih
    have h2 := Nat.mul_le_mul_left (u i) (hadj j)
    apply (mul_le_mul_iff_left₀ (hu j)).mp
    calc
      (u (i + 1) * u (j + 1)) * u j = (u (i + 1) * u j) * u (j + 1) := by ring
      _ ≤ (u i * u (j + 1)) * u (j + 1) := h1
      _ = u i * (u (j + 1) * u (j + 1)) := by ring
      _ ≤ u i * (u j * u (j + 2)) := h2
      _ = (u i * u (j + 2)) * u j := by ring

theorem exchange_of_adjacent {u : ℕ → ℕ} (hu : ∀ i, 0 < u i)
    (hadj : (fun u : ℕ → ℕ ↦ ∀ i : ℕ, u (i + 1) * u (i + 1) ≤ u i * u (i + 2)) u) (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    u a * u b ≤ u (a - 1) * u (b + 1) := by
  have h := ratio_cross_of_adjacent hu hadj (a - 1) b (by omega)
  rwa [show a - 1 + 1 = a by omega] at h

end A235112PrimeRatio
end

/- MatulaMain.lean -/
section
namespace OMA.R_oeis_a235112_R1

open OMA.S_oeis_a235112 A235112 A235112Reroot A235112PrimeRatio

private theorem prime_two_eq : prime 2 = 3 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 3) (by decide)
  rw [show Nat.count Nat.Prime 3 = 1 by decide] at h
  exact h

private theorem prime_four_eq : prime 4 = 7 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 7) (by decide)
  rw [show Nat.count Nat.Prime 7 = 3 by decide] at h
  exact h

private theorem majorant_next (s : ℕ) (hs : 0 < s) : prime ((fun s : ℕ ↦ match s with | 0 => 1 | 1 => 2 | 2 => 4 | i + 3 => (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i) (s - 1)) ≤ (fun s : ℕ ↦ match s with | 0 => 1 | 1 => 2 | 2 => 4 | i + 3 => (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i) s := by
  by_cases h : s ≤ 3
  · interval_cases s
    · change prime 1 ≤ 2
      simp [prime, Nat.nth_prime_zero_eq_two]
    · change prime 2 ≤ 4
      norm_num [prime_two_eq]
    · change prime 4 ≤ 8
      norm_num [prime_four_eq]
  · let k := s - 4
    have hprev : s - 1 = k + 3 := by dsimp [k]; omega
    have hnext : s = (k + 1) + 3 := by dsimp [k]; omega
    have hrec : (fun s : ℕ ↦ match s with | 0 => 1 | 1 => 2 | 2 => 4 | i + 3 => (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i) s = (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (k + 1) := (congrArg (fun s : ℕ ↦ match s with | 0 => 1 | 1 => 2 | 2 => 4 | i + 3 => (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i) hnext).trans (U_add_three (k + 1))
    rw [hprev, U_add_three, hrec, weight_succ]

private theorem majorant_center (n : ℕ) (hn : 7 ≤ n) :
    (fun s : ℕ ↦ match s with | 0 => 1 | 1 => 2 | 2 => 4 | i + 3 => (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i) (n / 2) * (fun s : ℕ ↦ match s with | 0 => 1 | 1 => 2 | 2 => 4 | i + 3 => (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i) ((n - 1) / 2) = A235120 (n - 6) := by
  let L := n - 7
  have hleft : n / 2 = (L - L / 2) + 3 := by dsimp [L]; omega
  have hright : (n - 1) / 2 = L / 2 + 3 := by dsimp [L]; omega
  have hindex : n - 6 = L + 1 := by dsimp [L]; omega
  rw [hleft, hright, U_add_three, U_add_three, hindex, ← centralLabel_eq, Nat.mul_comm]

/- Rosser's lower bound for the one-indexed primes (Rosser–Schoenfeld, (3.12)). -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n → (n : ℝ) * Real.log n < (prime n : ℝ)

/- The upper bound for the one-indexed primes (Rosser–Schoenfeld, (3.13)). -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → (prime n : ℝ) < (n : ℝ) * (Real.log n + Real.log (Real.log n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235112.main := by
  intro hlower hupper n hn
  have hw := weight_adjacentRatio hlower hupper
  have hu : (fun u : ℕ → ℕ ↦ ∀ a b : ℕ, 0 < a → a ≤ b → u a * u b ≤ u (a - 1) * u (b + 1)) (fun s : ℕ ↦ match s with | 0 => 1 | 1 => 2 | 2 => 4 | i + 3 => (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i) := exchange_of_adjacent U_pos (U_adjacentRatio hw)
  have hshift (a b k : ℕ) (hab : a ≤ b) (hk : k ≤ a) :
      (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) a * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) b ≤ (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (a - k) * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (b + k) :=
    shift_units (exchange_of_adjacent weight_pos hw) hab k hk
  have hvprime {m : ℕ} (hm : 0 < m) : V (prime m) = V m + 1 := by
    simpa only [Nat.add_comm] using value_prime hm
  have hpoint (x : ℕ) (hx : x ∈ MIndex '' {m : ℕ | 1 ≤ m ∧ V m = n}) :
      x ≤ A235120 (n - 6) := by
    obtain ⟨m, ⟨hm, hm'⟩, rfl⟩ := hx
    have h := mIndex_upper (fun s : ℕ ↦ match s with | 0 => 1 | 1 => 2 | 2 => 4 | i + 3 => (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) i) hu U_zero majorant_next m hm
    rw [hm', majorant_center n hn] at h
    exact h
  have hbdd : BddAbove (MIndex '' {m : ℕ | 1 ≤ m ∧ V m = n}) :=
    ⟨A235120 (n - 6), hpoint⟩
  have hnonempty : (MIndex '' {m : ℕ | 1 ≤ m ∧ V m = n}).Nonempty := by
    let L := n - 7
    have hs := rootLabel_size value_one value_mul_add_one hvprime (centralLabel_isRoot L)
    have hsize : V ((fun L : ℕ ↦ (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L / 2) * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - L / 2)) L) = n := by rw [hs.2]; dsimp [L]; omega
    exact ⟨MIndex ((fun L : ℕ ↦ (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L / 2) * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - L / 2)) L), ⟨(fun L : ℕ ↦ (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L / 2) * (fun i : ℕ ↦ OMA.S_oeis_a235112.b (i + 1)) (L - L / 2)) L, ⟨hs.1, hsize⟩, rfl⟩⟩
  exact le_antisymm (csSup_le hnonempty hpoint)
    (lowerBound value_one value_mul_add_one hvprime hshift n hn hbdd)

end OMA.R_oeis_a235112_R1
end
