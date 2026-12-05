import OMAStatements.S_oeis_a378576
import Mathlib

namespace R378576
open OMA.S_oeis_a378576

section
variable {R S : Type*} [CommRing R] [CommRing S]

lemma pm (f : R →+* S) (g : ℕ → R) : ∀ k n, f (powSeq g k n) = powSeq (f ∘ g) k n
  | 0, n => by simp only [powSeq]; split_ifs <;> simp
  | k + 1, n => by simp [powSeq, map_sum, map_mul, pm f g k]

lemma im (f : R →+* S) (u : ℕ → R) : ∀ r n, f (iterComp u r n) = iterComp (f ∘ u) r n
  | 0, n => by simp only [iterComp]; split_ifs <;> simp
  | r + 1, n => by simp only [iterComp, comp, map_sum, map_mul, pm, im f u r, Function.comp_def]

lemma pc (g g' : ℕ → R) (N : ℕ) (h : ∀ j ≤ N, g j = g' j) :
    ∀ k n, n ≤ N → powSeq g k n = powSeq g' k n
  | 0, _, _ => rfl
  | k + 1, n, hn => Finset.sum_congr rfl fun i hi => by
    have := Finset.mem_range.mp hi
    rw [h i (by omega), pc g g' N h k (n - i) (by omega)]

lemma ic (u u' : ℕ → R) (N : ℕ) (hu : ∀ j ≤ N, u j = u' j) :
    ∀ r n, n ≤ N → iterComp u r n = iterComp u' r n
  | 0, _, _ => rfl
  | r + 1, n, hn => by
    show comp u _ n = comp u' _ n
    simp only [comp]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.mp hk
    rw [hu k (by omega), pc _ _ N (ic u u' N hu r) k n hn]

lemma pl (g : ℕ → R) (hg : g 0 = 0) : ∀ k n, n < k → powSeq g k n = 0
  | 0, _, hn => absurd hn (Nat.not_lt_zero _)
  | k + 1, n, hn => Finset.sum_eq_zero fun i hi => by
    have := Finset.mem_range.mp hi
    rcases i with _ | i
    · rw [hg, zero_mul]
    · rw [pl g hg k (n - (i + 1)) (by omega), mul_zero]

def cm (m : R) (n : ℕ) : R := if n = 0 then 0 else m ^ (n - 1)

lemma cs (m : R) (i : ℕ) : cm m (i + 1) = (if i = 0 then 1 else 0) + m * cm m i := by
  rcases i with _ | i <;> simp [cm, pow_succ']

lemma pr (m : R) (k n : ℕ) :
    powSeq (cm m) (k + 1) (n + 1) = powSeq (cm m) k n + m * powSeq (cm m) (k + 1) n := by
  change ∑ i ∈ Finset.range (n + 2), _ = _
  rw [Finset.sum_range_succ' _ (n + 1), show cm m 0 = 0 from rfl, zero_mul, add_zero]
  simp [cs, Nat.add_sub_add_right, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum,
    powSeq]

lemma ccm (m : R) : ∀ n, comp (cm (1 : R)) (cm m) n = cm (m + 1) n
  | 0 => by simp [comp, cm]
  | n + 1 => by
    have co : ∀ k, comp (cm (1 : R)) (cm m) k = ∑ j ∈ Finset.range k, powSeq (cm m) (j + 1) k :=
      fun k => by rw [comp, Finset.sum_range_succ']; simp [cm]
    rw [co, cs, ← ccm m n, co]
    simp only [pr, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_range_succ' (fun j => powSeq (cm m) j n),
      Finset.sum_range_succ (fun j => powSeq (cm m) (j + 1) n),
      pl (cm m) (by simp [cm]) (n + 1) n (Nat.lt_succ_self n)]
    rw [show powSeq (cm m) 0 n = if n = 0 then 1 else 0 from rfl]
    ring

lemma icm : ∀ (r : ℕ) n, iterComp (cm (1 : R)) r n = cm (r : R) n
  | 0, 0 => by simp [iterComp, cm]
  | 0, n + 1 => by simp [iterComp, cm, zero_pow_eq]
  | r + 1, n => by
    have hf : iterComp (cm (1 : R)) r = cm (r : R) := funext (icm r)
    show comp (cm (1 : R)) _ n = _
    rw [hf, ccm, Nat.cast_succ]

end
end R378576

open OMA.S_oeis_a378576 R378576 in
theorem OMA.solution : type_of% @OMA.S_oeis_a378576.main := by
  intro a ha0 hrec n hn
  have hcast : ∀ m, ((a m : ℤ) : ZMod 5) = cm (1 : ZMod 5) m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases m with _ | m
      · simp [ha0, cm]
      · rw [hrec m]; push_cast
        have hm := im (Int.castRingHom (ZMod 5)) a 6 m
        simp only [eq_intCast, Function.comp_def] at hm
        rw [hm, ic _ (cm 1) m (fun j hj => ih j (by omega)) 6 m le_rfl, icm,
          show ((6 : ℕ) : ZMod 5) = 1 by decide, cs, one_mul]
  have h := hcast n
  rw [show cm (1 : ZMod 5) n = 1 by simp [cm, show n ≠ 0 by omega], ← Int.cast_one] at h
  exact_mod_cast (ZMod.intCast_eq_intCast_iff (a n) 1 5).mp h
