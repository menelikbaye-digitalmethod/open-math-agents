import OMAStatements.S_oeis_a382590
import Mathlib

namespace OMA.A382590Proof
open OMA.S_oeis_a382590

def b (n : ℕ) : ℤ := (ab n).2

lemma a_succ_succ (n : ℕ) : a (n + 2) = a (n + 1) * b n + a n * b (n + 1) := by
  simp [a, b, ab]

lemma b_succ_succ (n : ℕ) : b (n + 2) = a (n + 1) * b n - a n * b (n + 1) := by
  simp [a, b, ab]

/-- linear-time state over a ring -/
def step {R : Type*} [CommRing R] (s : (R × R) × (R × R)) : (R × R) × (R × R) :=
  (s.2, (s.2.1 * s.1.2 + s.1.1 * s.2.2, s.2.1 * s.1.2 - s.1.1 * s.2.2))

def stL (R : Type*) [CommRing R] : ℕ → (R × R) × (R × R)
  | 0 => ((1, 1), (2, 1))
  | (n + 1) => step (stL R n)

lemma stL_spec (R : Type*) [CommRing R] (n : ℕ) :
    stL R n = (((a n : R), (b n : R)), ((a (n + 1) : R), (b (n + 1) : R))) := by
  induction n with
  | zero => simp [stL, a, b, ab]
  | succ n ih =>
    rw [stL, ih]
    simp only [step, a_succ_succ, b_succ_succ]
    push_cast
    rfl

lemma stL_add (R : Type*) [CommRing R] (n k : ℕ) : stL R (n + k) = step^[k] (stL R n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, stL, ih, Function.iterate_succ_apply']

lemma stL_periodic (R : Type*) [CommRing R] (n0 p : ℕ) (h : stL R (n0 + p) = stL R n0) :
    ∀ n, n0 ≤ n → stL R (n + p) = stL R n := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show n0 + k + p = (n0 + p) + k by omega, stL_add, h, ← stL_add]

lemma per5 : stL (ZMod 5) (3 + 12) = stL (ZMod 5) 3 := by decide
lemma per7 : stL (ZMod 7) (7 + 24) = stL (ZMod 7) 7 := by decide

lemma a_ne_zero (n : ℕ) : a n ≠ 0 := by
  intro h0
  have h5 : ((a n : ℤ) : ZMod 5) = 0 := by rw [h0]; simp
  have h7 : ((a n : ℤ) : ZMod 7) = 0 := by rw [h0]; simp
  have e5 : ∀ m, ((a m : ℤ) : ZMod 5) = (stL (ZMod 5) m).1.1 := fun m => by rw [stL_spec]
  have e7 : ∀ m, ((a m : ℤ) : ZMod 7) = (stL (ZMod 7) m).1.1 := fun m => by rw [stL_spec]
  -- reduce n
  have red5 : ∀ m, 3 ≤ m → stL (ZMod 5) m = stL (ZMod 5) (3 + (m - 3) % 12) := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm' : m < 15
      · congr 1; omega
      · have := stL_periodic (ZMod 5) 3 12 per5 (m - 12) (by omega)
        rw [show m - 12 + 12 = m by omega] at this
        rw [this, ih (m - 12) (by omega) (by omega)]
        congr 2; omega
  have red7 : ∀ m, 7 ≤ m → stL (ZMod 7) m = stL (ZMod 7) (7 + (m - 7) % 24) := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm' : m < 31
      · congr 1; omega
      · have := stL_periodic (ZMod 7) 7 24 per7 (m - 24) (by omega)
        rw [show m - 24 + 24 = m by omega] at this
        rw [this, ih (m - 24) (by omega) (by omega)]
        congr 2; omega
  rw [e5] at h5
  rw [e7] at h7
  by_cases hs : n < 7
  · interval_cases n <;> revert h5 h7 <;> decide
  · rw [red7 n (by omega)] at h7
    rw [red5 n (by omega)] at h5
    have hr : (n - 7) % 24 < 24 := Nat.mod_lt _ (by omega)
    have key : ∀ r, r < 24 → (stL (ZMod 7) (7 + r)).1.1 = 0 → (stL (ZMod 5) (3 + (r + 4) % 12)).1.1 = 0 → False := by
      decide
    apply key _ hr h7
    rw [show (n - 3) % 12 = ((n - 7) % 24 + 4) % 12 by omega] at h5
    exact h5


lemma a_dvd (n : ℕ) : a (n + 1) ∣ a (n + 4) := by
  have h4 := a_succ_succ (n + 2)
  have h3 := a_succ_succ (n + 1)
  have h2 := a_succ_succ n
  have g3 := b_succ_succ (n + 1)
  have g2 := b_succ_succ n
  refine ⟨2 * b (n + 1) * (a (n + 2) * b n - a n * b (n + 2)), ?_⟩
  rw [h4, h3, g3, g2, h2]
  ring


lemma sort_split (T : Finset ℕ) (c : ℕ) : T.sort (· ≤ ·) =
    (T.filter (· ≤ c)).sort (· ≤ ·) ++ (T.filter (fun x => ¬ x ≤ c)).sort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _) ?_ ?_
  · rw [List.pairwise_append]
    refine ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, ?_⟩
    intro x hx y hy
    simp only [Finset.mem_sort, Finset.mem_filter] at hx hy
    omega
  · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)]
    · intro x
      simp only [List.mem_append, Finset.mem_sort, Finset.mem_filter]
      tauto
    · rw [List.nodup_append]
      refine ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, ?_⟩
      intro x hx y hy
      simp only [Finset.mem_sort, Finset.mem_filter] at hx hy
      omega

lemma getD_split (T : Finset ℕ) (c i : ℕ) (hi : i < (T.filter (· ≤ c)).card) :
    (T.sort (· ≤ ·)).getD i 0 = ((T.filter (· ≤ c)).sort (· ≤ ·)).getD i 0 := by
  rw [sort_split T c, List.getD_append]
  rw [Finset.length_sort]; exact hi

lemma getD_out (T : Finset ℕ) (i : ℕ) (hi : T.card ≤ i) : (T.sort (· ≤ ·)).getD i 0 = 0 := by
  apply List.getD_eq_default
  rw [Finset.length_sort]; exact hi


-- membership lemma for prime factors filtered
lemma mem_pf_filter (z : ℤ) (hz : z ≠ 0) (c p : ℕ) :
    p ∈ (Nat.primeFactors z.natAbs).filter (· ≤ c) ↔ p ∈ (Finset.range (c + 1)).filter
      (fun q : ℕ => q.Prime ∧ (q : ℤ) ∣ z) := by
  simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_range]
  constructor
  · rintro ⟨⟨hp, hd, -⟩, hc⟩
    exact ⟨by omega, hp, Int.natCast_dvd.mpr hd⟩
  · rintro ⟨hc, hp, hd⟩
    exact ⟨⟨hp, Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr hz⟩, by omega⟩

lemma dvd_iff_val (z : ℤ) (M q : ℕ) [NeZero M] (hq : q ∣ M) :
    (q : ℤ) ∣ z ↔ q ∣ ((z : ZMod M).val) := by
  have h1 : (((z : ZMod M).val : ℕ) : ℤ) = z % (M : ℤ) := ZMod.val_intCast z
  rw [← Int.natCast_dvd_natCast, h1]
  have hq' : (q : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr hq
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.emod_emod_of_dvd _ hq']


/-- prime factor set of `|a n|` -/
def D (n : ℕ) : Finset ℕ := Nat.primeFactors (a n).natAbs

lemma D_mono (n j : ℕ) (hn : 1 ≤ n) : D n ⊆ D (n + 3 * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine ih.trans ?_
    obtain ⟨m, hm⟩ : ∃ m, n + 3 * j = m + 1 := ⟨n + 3 * j - 1, by omega⟩
    have hd := a_dvd m
    rw [show n + 3 * (j + 1) = m + 4 by omega, hm]
    exact Nat.primeFactors_mono (Int.natAbs_dvd_natAbs.mpr hd) (Int.natAbs_ne_zero.mpr (a_ne_zero _))

lemma per_class (k r : ℕ) : ∃ n0 c : ℕ, ∃ b : Bool, ∀ n, n0 ≤ n → n % 3 = r % 3 →
    ∀ C, c ≤ C → (b = true → k ≤ ((D n).filter (· ≤ C)).card) ∧ (b = false → (D n).card < k) := by
  by_cases h : ∃ n0, 1 ≤ n0 ∧ n0 % 3 = r % 3 ∧ k ≤ (D n0).card
  · obtain ⟨n0, h1, h2, h3⟩ := h
    refine ⟨n0, (D n0).sup id, true, ?_⟩
    intro n hn hr C hC
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = n0 + 3 * j := ⟨(n - n0) / 3, by omega⟩
    refine h3.trans (Finset.card_le_card ?_)
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨D_mono n0 j h1 hx, ?_⟩
    exact (Finset.le_sup (f := id) hx).trans hC
  · push Not at h
    refine ⟨1, 0, false, ?_⟩
    intro n hn hr C _
    exact ⟨fun h => by simp at h, fun _ => h n hn hr⟩

theorem main_proof : type_of% @OMA.S_oeis_a382590.main := by
  intro k hk
  choose n0 c b hb using per_class k
  set N0 := n0 0 + n0 1 + n0 2 with hN0
  set C := c 0 + c 1 + c 2 with hC
  set M := C.factorial with hM
  have : NeZero M := ⟨(Nat.factorial_pos C).ne'⟩
  let X : ℕ → Finset ℕ := fun n =>
    (Finset.range (C + 1)).filter (fun q : ℕ => q.Prime ∧ q ∣ ((a n : ZMod M).val))
  let F : ℕ → Finset ℕ → ℕ := fun r T =>
    if b r = true then (T.sort (· ≤ ·)).getD (k - 1) 0 else 0
  have hX : ∀ n, (D n).filter (· ≤ C) = X n := by
    intro n
    ext q
    rw [D, mem_pf_filter (a n) (a_ne_zero n) C q]
    simp only [X, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hq, hp, hd⟩
      exact ⟨hq, hp, (dvd_iff_val (a n) M q (Nat.dvd_factorial hp.pos (by omega))).mp hd⟩
    · rintro ⟨hq, hp, hd⟩
      exact ⟨hq, hp, (dvd_iff_val (a n) M q (Nat.dvd_factorial hp.pos (by omega))).mpr hd⟩
  have hf : ∀ n, N0 ≤ n → kthPrimeFactor k (a n).natAbs = F (n % 3) (X n) := by
    intro n hn
    have hr : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hn0 : n0 (n % 3) ≤ n := by
      interval_cases h : n % 3 <;> omega
    have hc0 : c (n % 3) ≤ C := by
      interval_cases h : n % 3 <;> omega
    have H := hb (n % 3) n hn0 (by rw [Nat.mod_mod]) C hc0
    simp only [F, kthPrimeFactor]
    cases hbr : b (n % 3) with
    | true =>
      simp only [if_true]
      have hk' := H.1 hbr
      rw [← hX n]
      exact getD_split (D n) C (k - 1) (by omega)
    | false =>
      simp only [Bool.false_eq_true, if_false]
      exact getD_out (D n) (k - 1) (by have := H.2 hbr; omega)
  -- pigeonhole on the state mod M
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun t : ℕ => stL (ZMod M) (3 * t))
  have key : ∀ i j : ℕ, i < j → stL (ZMod M) (3 * i) = stL (ZMod M) (3 * j) →
      ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n →
        kthPrimeFactor k (a (n + p)).natAbs = kthPrimeFactor k (a n).natAbs := by
    intro i j hlt he
    refine ⟨N0 + 3 * i, 3 * (j - i), by omega, ?_⟩
    intro n hn
    have hper := stL_periodic (ZMod M) (3 * i) (3 * (j - i))
      (by rw [show 3 * i + 3 * (j - i) = 3 * j by omega]; exact he.symm) n (by omega)
    rw [hf n (by omega), hf (n + 3 * (j - i)) (by omega)]
    have hmod : (n + 3 * (j - i)) % 3 = n % 3 := by omega
    have hval : ((a (n + 3 * (j - i)) : ℤ) : ZMod M) = ((a n : ℤ) : ZMod M) := by
      have e1 := congrArg (fun s => s.1.1) hper
      simpa [stL_spec] using e1
    simp only [X, hmod, hval]
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h heq
  · exact key j i h heq.symm

end OMA.A382590Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a382590.main := OMA.A382590Proof.main_proof
