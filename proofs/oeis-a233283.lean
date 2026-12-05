import OMAStatements.S_oeis_a233283
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.Pigeonhole

namespace Proof_S_oeis_a233283
open OMA.S_oeis_a233283 Finset

lemma exists_fib_dvd (m : ℕ) (hm : 0 < m) : ∃ n, 0 < n ∧ m ∣ Nat.fib n := by
  have : NeZero m := ⟨hm.ne'⟩
  let f : ℕ → ZMod m × ZMod m := fun k => ((Nat.fib k : ZMod m), (Nat.fib (k+1) : ZMod m))
  have key : ∀ i p, f i = f (i + p) → f 0 = f p := by
    intro i p h
    induction i with
    | zero => simpa using h
    | succ i ih =>
      apply ih
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      have e1 : (Nat.fib (i+2) : ZMod m) = Nat.fib i + Nat.fib (i+1) := by
        rw [Nat.fib_add_two]; push_cast; ring
      have e2 : (Nat.fib (i+p+2) : ZMod m) = Nat.fib (i+p) + Nat.fib (i+p+1) := by
        rw [Nat.fib_add_two]; push_cast; ring
      have h1' : (Nat.fib (i+1) : ZMod m) = Nat.fib (i+p+1) := by
        have : i + 1 + p = i + p + 1 := by ring
        simpa [f, this] using h1
      have h2' : (Nat.fib (i+2) : ZMod m) = Nat.fib (i+p+2) := by
        have : i + 1 + p + 1 = i + p + 2 := by ring
        simpa [f, this] using h2
      refine Prod.ext ?_ ?_
      · show (Nat.fib i : ZMod m) = Nat.fib (i+p)
        linear_combination h2' - h1' - e1 + e2
      · show (Nat.fib (i+1) : ZMod m) = Nat.fib (i+p+1)
        exact h1'
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨j - i, by omega, ?_⟩
    have := key i (j - i) (by rw [show i + (j - i) = j by omega]; exact hf)
    have h0 := (Prod.ext_iff.1 this).1
    simp only [f, Nat.fib_zero, Nat.cast_zero] at h0
    exact (ZMod.natCast_eq_zero_iff _ _).1 h0.symm
  · refine ⟨i - j, by omega, ?_⟩
    have := key j (i - j) (by rw [show j + (i - j) = i by omega]; exact hf.symm)
    have h0 := (Prod.ext_iff.1 this).1
    simp only [f, Nat.fib_zero, Nat.cast_zero] at h0
    exact (ZMod.natCast_eq_zero_iff _ _).1 h0.symm

lemma rank_spec (m : ℕ) (hm : 0 < m) : 0 < sourceRank m ∧ m ∣ Nat.fib (sourceRank m) :=
  Nat.sInf_mem (exists_fib_dvd m hm)

lemma rank_le (m n : ℕ) (h : 0 < n) (hd : m ∣ Nat.fib n) : sourceRank m ≤ n :=
  Nat.sInf_le ⟨h, hd⟩

lemma dvd_fib_iff (m n : ℕ) (hm : 0 < m) : m ∣ Nat.fib n ↔ sourceRank m ∣ n := by
  obtain ⟨ha, hd⟩ := rank_spec m hm
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact dvd_zero _
    have hg : m ∣ Nat.fib (Nat.gcd (sourceRank m) n) := by
      rw [Nat.fib_gcd]; exact Nat.dvd_gcd hd h
    have hpos : 0 < Nat.gcd (sourceRank m) n := Nat.gcd_pos_of_pos_left _ ha
    have h1 := rank_le m _ hpos hg
    have h2 : Nat.gcd (sourceRank m) n = sourceRank m :=
      le_antisymm (Nat.gcd_le_left _ ha) h1
    rw [← h2]; exact Nat.gcd_dvd_right _ _
  · intro h; exact hd.trans (Nat.fib_dvd _ _ h)

lemma lcm_pos (m : ℕ) : 0 < sourceLCM m := by
  unfold sourceLCM
  apply Nat.pos_of_ne_zero
  intro h
  rw [Finset.lcm_eq_zero_iff] at h
  obtain ⟨j, -, hj⟩ := h
  exact (rank_spec (j+1) (Nat.succ_pos j)).1.ne' hj

lemma lcm_dvd_iff' (m n : ℕ) :
    sourceLCM m ∣ n ↔ ∀ i : ℕ, 0 < i → i ≤ m → i ∣ Nat.fib n := by
  unfold sourceLCM
  rw [Finset.lcm_dvd_iff]
  constructor
  · intro h i hi him
    have := h (i-1) (by rw [Finset.mem_range]; omega)
    rw [dvd_fib_iff i n hi]
    have e : i - 1 + 1 = i := by omega
    rwa [e] at this
  · intro h j hj
    rw [Finset.mem_range] at hj
    rw [← dvd_fib_iff (j+1) n (by omega)]
    exact h (j+1) (by omega) (by omega)

lemma lcm_mono' {a b : ℕ} (h : a ≤ b) : sourceLCM a ∣ sourceLCM b :=
  Finset.lcm_mono (Finset.range_mono h)

open Classical in
lemma depth_iff (n : ℕ) (hn : 0 < n) (m : ℕ) : sourceLCM m ∣ n ↔ m ≤ sourceDepth n := by
  have hmem : ∀ m, m ∈ (range (Nat.fib n+1)).filter
      (fun m => ∀ i : ℕ,0 < i → i≤m → i∣Nat.fib n) ↔ sourceLCM m ∣ n := by
    intro m
    rw [Finset.mem_filter, Finset.mem_range, ← lcm_dvd_iff']
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩
      have hf := Nat.fib_pos.mpr hn
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · omega
      · have := (lcm_dvd_iff' m n).1 h m hm le_rfl
        have := Nat.le_of_dvd hf this; omega
  constructor
  · intro h; exact Finset.le_sup (f := id) ((hmem m).2 h)
  · intro h
    have hne : ((range (Nat.fib n+1)).filter
      (fun m => ∀ i : ℕ,0 < i → i≤m → i∣Nat.fib n)).Nonempty :=
      ⟨0, (hmem 0).2 (by rw [lcm_dvd_iff']; intro i hi hi0; omega)⟩
    obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_sup _ hne id
    unfold sourceDepth at h
    rw [hdeq] at h
    exact (lcm_mono' h).trans ((hmem d).1 hd)

lemma rec_of_L (j : ℕ) : recordAt sourceDepth (sourceLCM j) := by
  refine ⟨lcm_pos j, ?_⟩
  intro k hk hkn
  have h1 : j ≤ sourceDepth (sourceLCM j) := (depth_iff _ (lcm_pos j) j).1 dvd_rfl
  by_contra hc
  push Not at hc
  have h2 : sourceLCM j ∣ k := (depth_iff k hk j).2 (h1.trans hc)
  have := Nat.le_of_dvd hk h2
  omega

end Proof_S_oeis_a233283

open Proof_S_oeis_a233283 in
theorem OMA.solution : type_of% @OMA.S_oeis_a233283.main := by
  refine ⟨fun n => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨j, -, rfl⟩; exact rec_of_L j
  · rintro ⟨hn, hrec⟩
    set d := OMA.S_oeis_a233283.sourceDepth n with hd
    have hLd : OMA.S_oeis_a233283.sourceLCM d ∣ n := (depth_iff n hn d).2 le_rfl
    have hLeq : OMA.S_oeis_a233283.sourceLCM d = n := by
      by_contra hne
      have hlt : OMA.S_oeis_a233283.sourceLCM d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hLd) hne
      have h1 := hrec _ (lcm_pos d) hlt
      have h2 : d ≤ OMA.S_oeis_a233283.sourceDepth (OMA.S_oeis_a233283.sourceLCM d) :=
        (depth_iff _ (lcm_pos d) d).1 dvd_rfl
      omega
    have hd1 : 1 ≤ d := by
      apply (depth_iff n hn 1).1
      rw [lcm_dvd_iff']
      intro i hi hi1
      have : i = 1 := by omega
      subst this; exact one_dvd _
    have hex : ∃ j, 0 < j ∧ OMA.S_oeis_a233283.sourceLCM j = n := ⟨d, hd1, hLeq⟩
    classical
    refine ⟨Nat.find hex, ⟨(Nat.find_spec hex).1, ?_⟩, (Nat.find_spec hex).2⟩
    intro k hk hkj
    have hk' : OMA.S_oeis_a233283.sourceLCM k ≠ n := fun h => Nat.find_min hex hkj ⟨hk, h⟩
    have hdvd := lcm_mono' hkj.le
    rw [(Nat.find_spec hex).2] at hdvd ⊢
    exact lt_of_le_of_ne (Nat.le_of_dvd hn hdvd) hk'
  · intro B
    refine ⟨OMA.S_oeis_a233283.sourceLCM (Nat.fib B + 1), ?_, rec_of_L _⟩
    have h1 : Nat.fib B + 1 ∣ Nat.fib (OMA.S_oeis_a233283.sourceLCM (Nat.fib B + 1)) :=
      (lcm_dvd_iff' _ _).1 dvd_rfl _ (by omega) le_rfl
    have h2 := Nat.le_of_dvd (Nat.fib_pos.mpr (lcm_pos _)) h1
    by_contra hc
    push Not at hc
    have := Nat.fib_mono hc
    omega
