import FormalConjectures.ErdosProblems.«40»

/-!
# Finite tests for individual denominators in Erdős problem 40

At a fixed representation bound and cutoff `T`, `survivors` enumerates subsets of
`{0, ..., T}` satisfying the representation cap and prefix density lower bounds.
Compactness of `{0, 1}^ℕ` yields an equivalence with `Erdos40.Erdos40For g`, and
filtering `profiles` to coordinatewise-maximal rows yields the finite-table criterion
in `OMA.answer`.
-/

namespace Erdos40Windows

open AdditiveCombinatorics Filter Real Set Finset

def pairCount (B : Finset ℕ) (s : ℕ) : ℕ :=
  ((HasAntidiagonal.antidiagonal s).filter fun p : ℕ × ℕ => p.1 ∈ B ∧ p.2 ∈ B).card

def prefixCount (B : Finset ℕ) (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (· ∈ B)).card

def survivors (q : ℕ → ℕ) (k T : ℕ) : Finset (Finset ℕ) :=
  (range (T + 1)).powerset.filter fun B =>
    (∀ s : Fin (T + 1), pairCount B s ≤ k) ∧
    (∀ n : Fin (T + 1), k ≤ n.val → q n ≤ prefixCount B n)

lemma mem_survivors {q : ℕ → ℕ} {k T : ℕ} {B : Finset ℕ} :
    B ∈ survivors q k T ↔ B ⊆ range (T + 1) ∧
      (∀ s ≤ T, pairCount B s ≤ k) ∧ (∀ n ≤ T, k ≤ n → q n ≤ prefixCount B n) := by
  simp only [survivors, mem_filter, Finset.mem_powerset, Fin.forall_iff, Nat.lt_succ_iff]

noncomputable def trunc (A : Set ℕ) (T : ℕ) : Finset ℕ :=
  by classical exact (range (T + 1)).filter (· ∈ A)

lemma mem_trunc {A : Set ℕ} {i T : ℕ} : i ∈ trunc A T ↔ i ∈ range (T + 1) ∧ i ∈ A := by
  classical exact mem_filter

lemma pairCount_trunc (A : Set ℕ) {s T : ℕ} (hs : s ≤ T) : pairCount (trunc A T) s = sumRep A s := by
  classical
  rw [pairCount, sumRep_def]; congr 1
  refine filter_congr fun p hp => ?_
  have := HasAntidiagonal.mem_antidiagonal.1 hp
  simp [trunc, show p.1 < T + 1 by omega, show p.2 < T + 1 by omega]

lemma prefixCount_trunc (A : Set ℕ) {n T : ℕ} (hn : n ≤ T) :
    prefixCount (trunc A T) n = (A ∩ Set.Icc 1 n).ncard := by
  classical
  have heq : ↑((Finset.Icc 1 n).filter (· ∈ trunc A T)) = A ∩ Set.Icc 1 n := by
    ext i
    simp only [mem_coe, mem_filter, Finset.mem_Icc, trunc, Finset.mem_range, Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨fun ⟨hi, _, ha⟩ => ⟨ha, hi⟩, fun ⟨ha, hi⟩ => ⟨hi, by omega, ha⟩⟩
  rw [← heq, Set.ncard_coe_finset, prefixCount]

lemma trunc_mem (q : ℕ → ℕ) (k T : ℕ) (A : Set ℕ) :
    trunc A T ∈ survivors q k T ↔
      (∀ s ≤ T, sumRep A s ≤ k) ∧ (∀ n, k ≤ n → n ≤ T → q n ≤ (A ∩ Set.Icc 1 n).ncard) := by
  classical
  have hsub : trunc A T ⊆ range (T + 1) := filter_subset _ _
  rw [mem_survivors, and_iff_right hsub]
  exact ⟨fun ⟨hr, hd⟩ => ⟨fun s hs => pairCount_trunc A hs ▸ hr s hs, fun n hk hn => prefixCount_trunc A hn ▸ hd n hn hk⟩,
    fun ⟨hr, hd⟩ => ⟨fun s hs => (pairCount_trunc A hs).symm ▸ hr s hs, fun n hn hk => (prefixCount_trunc A hn).symm ▸ hd n hk hn⟩⟩

def decode (f : ℕ → Bool) : Set ℕ := {n | f n = true}

lemma closed_prefix (q : ℕ → ℕ) (k T : ℕ) :
    IsClosed {f : ℕ → Bool | trunc (decode f) T ∈ survivors q k T} := by
  classical
  refine isOpen_compl_iff.1 <| isOpen_pi_iff.2 fun f hf =>
    ⟨range (T + 1), fun i => {f i}, fun i _ => ⟨isOpen_discrete _, rfl⟩, fun g hg => ?_⟩
  have heq : trunc (decode g) T = trunc (decode f) T := by
    ext i; simp only [mem_trunc, decode, Set.mem_ofPred_eq]
    by_cases hi : i ∈ range (T + 1)
    · rw [Set.mem_pi.1 hg i hi]
    · simp only [hi, false_and]
  change trunc (decode g) T ∉ survivors q k T
  exact heq ▸ hf

lemma finite_to_infinite (q : ℕ → ℕ) (k : ℕ) (h : ∀ T, (survivors q k T).Nonempty) :
    ∃ A : Set ℕ, (∀ s, sumRep A s ≤ k) ∧ ∀ n, k ≤ n → q n ≤ (A ∩ Set.Icc 1 n).ncard := by
  classical
  let K (T : ℕ) : Set (ℕ → Bool) := {f | trunc (decode f) T ∈ survivors q k T}
  have nested (T : ℕ) : K (T + 1) ⊆ K T := by
    intro f hf
    change trunc (decode f) (T + 1) ∈ survivors q k (T + 1) at hf
    obtain ⟨hr, hd⟩ := (trunc_mem q k (T + 1) (decode f)).1 hf
    exact (trunc_mem q k T (decode f)).2 ⟨fun s hs => hr s (by omega), fun n hk hn => hd n hk (by omega)⟩
  have inhab (T : ℕ) : (K T).Nonempty := by
    obtain ⟨B, hB⟩ := h T
    refine ⟨fun n => decide (n ∈ B), ?_⟩
    have heq : trunc (decode fun n => decide (n ∈ B)) T = B := by
      ext i; simp only [trunc, mem_filter, decode, Set.mem_ofPred_eq, decide_eq_true_eq]
      exact ⟨And.right, fun hi => ⟨(mem_survivors.1 hB).1 hi, hi⟩⟩
    change trunc (decode fun n => decide (n ∈ B)) T ∈ survivors q k T
    rwa [heq]
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K nested inhab (closed_prefix q k 0).isCompact (closed_prefix q k)
  have allFits (T : ℕ) := (trunc_mem q k T (decode f)).1 (Set.mem_iInter.1 hf T)
  exact ⟨decode f, fun s => (allFits s).1 s le_rfl, fun n hn => (allFits n).2 n hn le_rfl⟩

noncomputable def quota (g : ℕ → ℝ) (k n : ℕ) : ℕ := ⌈‖√(n : ℝ) / g n‖ / (↑(k + 1) : ℝ)⌉₊

lemma quota_le (g : ℕ → ℝ) (k n c : ℕ) :
    quota g k n ≤ c ↔ ‖√(n : ℝ) / g n‖ ≤ (↑(k + 1) : ℝ) * (c : ℝ) := by
  rw [quota, Nat.ceil_le, div_le_iff₀ (by positivity), mul_comm]

lemma erdos40For_iff_finite (g : ℕ → ℝ) :
    Erdos40.Erdos40For g ↔ ∀ k : ℕ, ∃ T ≥ k, survivors (quota g k) k T = ∅ := by
  classical
  constructor
  · intro h k; by_contra! hnone
    have hne (T : ℕ) : (survivors (quota g k) k T).Nonempty :=
      if hk : k ≤ T then hnone T hk
      else ⟨trunc ∅ T, (trunc_mem _ _ _ _).2 ⟨by simp [sumRep_def], fun _ _ _ => by omega⟩⟩
    obtain ⟨A, hr, hd⟩ := finite_to_infinite _ k hne
    have hlt : limsup (fun n => (sumRep A n : ℕ∞)) atTop < ⊤ :=
      (limsup_le_of_le (h := Eventually.of_forall fun n => by exact_mod_cast hr n)).trans_lt (ENat.natCast_lt_top k)
    refine hlt.ne (h A (Asymptotics.IsBigO.of_bound (↑(k + 1) : ℝ) ?_))
    filter_upwards [eventually_ge_atTop k] with n hn
    simpa only [Real.norm_natCast] using (quota_le g k n _).1 (hd n hn)
  · intro h A hdense; by_contra hlim
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 hlim
    obtain ⟨N, hN⟩ := eventually_atTop.1 <| eventually_lt_of_limsup_lt
      (show limsup (fun n => (sumRep A n : ℕ∞)) atTop < (↑(b + 1) : ℕ∞) by rw [← hb]; exact_mod_cast Nat.lt_succ_self b)
    let r := max b ((range N).sup (sumRep A))
    have hr (n : ℕ) : sumRep A n ≤ r :=
      if hn : N ≤ n then (Nat.le_of_lt_succ (by exact_mod_cast hN n hn)).trans (le_max_left ..)
      else (le_sup (f := sumRep A) (mem_range.2 (by omega))).trans (le_max_right ..)
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.1 hdense
    obtain ⟨L, hL⟩ := eventually_atTop.1 hC
    obtain ⟨c, hc⟩ := exists_nat_ge C
    let k := max r (max c L)
    obtain ⟨T, _, hT⟩ := h k
    have hmem : trunc A T ∈ survivors (quota g k) k T := (trunc_mem ..).2
      ⟨fun s _ => (hr s).trans (le_max_left ..), fun n hn _ => (quota_le ..).2 <| by
        have hb' := hL n (((le_max_right c L).trans (le_max_right ..)).trans hn)
        have hCk : C ≤ (↑(k + 1) : ℝ) := hc.trans (by exact_mod_cast Nat.le_succ_of_le ((le_max_left c L).trans (le_max_right ..)))
        simp only [Real.norm_natCast] at hb'
        exact hb'.trans (mul_le_mul_of_nonneg_right hCk (Nat.cast_nonneg _))⟩
    simp [hT] at hmem

def profiles (k T : ℕ) : Finset (Fin (T + 1) → ℕ) :=
  (survivors (fun _ => 0) k T).image fun B i => prefixCount B i.val

def maximalProfiles (k T : ℕ) : Finset (Fin (T + 1) → ℕ) :=
  (profiles k T).filter fun p => ∀ v ∈ profiles k T, (∀ i, p i ≤ v i) → ∀ i, v i ≤ p i

lemma finite_iff_profile_obstruction (g : ℕ → ℝ) (k T : ℕ) :
    survivors (quota g k) k T = ∅ ↔ ∀ p ∈ maximalProfiles k T,
      ∃ i : Fin (T + 1), k ≤ i.val ∧ (↑(k + 1) : ℝ) * (p i : ℝ) < ‖√(i.val : ℝ) / g i.val‖ := by
  classical
  have hsurv : (survivors (quota g k) k T).Nonempty ↔
      ∃ p ∈ maximalProfiles k T, ∀ i : Fin (T + 1), k ≤ i.val → quota g k i.val ≤ p i := by
    constructor
    · rintro ⟨B, hB⟩
      obtain ⟨hsub, hrep, hd⟩ := mem_survivors.1 hB
      have hp : (fun i : Fin (T + 1) => prefixCount B i.val) ∈ profiles k T :=
        mem_image.2 ⟨B, mem_survivors.2 ⟨hsub, hrep, by simp⟩, rfl⟩
      obtain ⟨v, hpv, hv⟩ := (profiles k T).exists_le_maximal hp
      exact ⟨v, mem_filter.2 ⟨hv.1, fun w hw hle => hv.2 hw hle⟩,
        fun i hi => (hd i.val (Nat.le_of_lt_succ i.isLt) hi).trans (hpv i)⟩
    · rintro ⟨p, hp, hd⟩
      obtain ⟨B, hB, rfl⟩ := mem_image.1 (mem_filter.1 hp).1
      obtain ⟨hsub, hrep, _⟩ := mem_survivors.1 hB
      exact ⟨B, mem_survivors.2 ⟨hsub, hrep, fun n hn hk => hd ⟨n, Nat.lt_succ_of_le hn⟩ hk⟩⟩
  rw [← Finset.not_nonempty_iff_eq_empty, hsurv]; push Not; simp only [← not_le, quota_le]

end Erdos40Windows

open Filter Real Erdos40Windows

def OMA.answer : Set (ℕ → ℝ) :=
  {g | Tendsto g atTop atTop ∧ ∀ k : ℕ, ∃ T ≥ k, ∀ p ∈ maximalProfiles k T,
    ∃ i : Fin (T + 1), k ≤ i.val ∧ (↑(k + 1) : ℝ) * (p i : ℝ) < ‖√(i.val : ℝ) / g i.val‖}

theorem OMA.solution : Erdos40.erdos_40.answer = OMA.answer → type_of% @Erdos40.erdos_40 := by
  intro h; rw [h]; ext g
  change (_ ∧ Erdos40.Erdos40For g) ↔ (_ ∧ _)
  simp only [erdos40For_iff_finite, finite_iff_profile_obstruction]
