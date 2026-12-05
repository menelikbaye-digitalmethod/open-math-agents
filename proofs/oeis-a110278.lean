import OMAStatements.S_oeis_a110278

namespace ConsecutiveDeficiency

open OMA.S_oeis_a110278

def divisors (n : ℕ) : List ℕ :=
  ((List.range n).filter (fun d => decide (1 ≤ d ∧ d ∣ n))).reverse

lemma mem_divisors {n d : ℕ} : d ∈ divisors n ↔ d < n ∧ 1 ≤ d ∧ d ∣ n := by
  simp [divisors]

lemma descending (n : ℕ) : (divisors n).Pairwise (· > ·) := by
  apply List.pairwise_reverse.mpr
  exact List.Pairwise.filter _ List.pairwise_lt_range

lemma split_divisors (r k : ℕ) (hk : 0 < k)
    (hq : ∀ q, 0 < q → q ≤ r → q ∣ k * r → q ∣ r) :
    divisors (k * r) =
      (divisors r).map (k * ·) ++ (divisors (k * r)).filter (· < k) := by
  apply (descending _).eq_of_mem_iff
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr ((descending r).imp (fun h => Nat.mul_lt_mul_of_pos_left h hk)),
      List.Pairwise.filter _ (descending _), ?_⟩
    intro a ha b hb
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    have hku := Nat.le_mul_of_pos_right k (mem_divisors.mp hu).2.1
    have hbk : b < k := by simpa using (List.mem_filter.mp hb).2
    exact lt_of_lt_of_le hbk hku
  · intro d
    rw [List.mem_append, List.mem_filter]
    constructor
    · intro hd
      by_cases hdk : d < k
      · exact Or.inr ⟨hd, by simpa using hdk⟩
      left
      obtain ⟨hdlt, hdpos, q, he⟩ := mem_divisors.mp hd
      have hqpos : 0 < q := by
        by_contra! hz
        have : q = 0 := by omega
        have hn : k * r = 0 := he.trans (by simp [this])
        omega
      have hqr : q ≤ r := by
        apply Nat.le_of_mul_le_mul_left _ hk
        rw [he]
        exact Nat.mul_le_mul_right q (by omega)
      obtain ⟨u, hu⟩ := hq q hqpos hqr ⟨d, by simpa [Nat.mul_comm] using he⟩
      have heq : k * u = d := by
        apply Nat.eq_of_mul_eq_mul_right hqpos
        calc
          k * u * q = k * (q * u) := by ac_rfl
          _ = d * q := by rwa [← hu]
      apply List.mem_map.mpr
      refine ⟨u, mem_divisors.mpr ⟨?_, ?_, ?_⟩, heq⟩
      · exact (Nat.mul_lt_mul_left hk).mp (heq.symm ▸ hdlt)
      · by_contra! hz
        have : u = 0 := by omega
        simp [this] at heq
        omega
      · exact ⟨q, by simpa [Nat.mul_comm] using hu⟩
    · rintro (hm | ⟨hd, _⟩)
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
        obtain ⟨hlt, hpos, hdiv⟩ := mem_divisors.mp hu
        exact mem_divisors.mpr ⟨Nat.mul_lt_mul_of_pos_left hlt hk, Nat.mul_pos hk hpos,
          Nat.mul_dvd_mul_left k hdiv⟩
      · exact hd

def step (a d : ℕ) : ℕ := if d ≤ a then a - d else a

lemma fold_zero (l : List ℕ) : l.foldl step 0 = 0 := by
  induction l with
  | nil => rfl
  | cons d l ih => simpa [List.foldl_cons, step] using ih

lemma fold_scale (k : ℕ) (hk : 0 < k) (l : List ℕ) (a : ℕ) :
    (l.map (k * ·)).foldl step (k * a) = k * l.foldl step a := by
  induction l generalizing a with
  | nil => rfl
  | cons d l ih =>
    simp only [List.map_cons, List.foldl_cons]
    have he : step (k * a) (k * d) = k * step a d := by
      by_cases h : d ≤ a
      · simp [step, h, Nat.mul_le_mul_left k h, Nat.mul_sub]
      · have h' := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge h) hk
        simp [step, h, Nat.not_le_of_gt h']
    rw [he, ih]

lemma lift_zero (r s : ℕ) (hr : 0 < r) (hs : ∀ q, 0 < q → q ≤ r → q ∣ s)
    (hz : greedyDeficiency r = 0) : greedyDeficiency (r + s) = 0 := by
  obtain ⟨v, hv⟩ := hs r hr le_rfl
  let k := v + 1
  have hk : 0 < k := Nat.succ_pos _
  have he : r + s = k * r := by rw [hv]; dsimp [k]; ring
  have hq : ∀ q, 0 < q → q ≤ r → q ∣ k * r → q ∣ r := by
    intro q hp hl hd
    exact (Nat.dvd_add_iff_left (hs q hp hl)).mpr (he ▸ hd)
  change (divisors r).foldl step r = 0 at hz
  change (divisors (r + s)).foldl step (r + s) = 0
  rw [he, split_divisors r k hk hq, List.foldl_append, fold_scale k hk, hz, Nat.mul_zero,
    fold_zero]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
lemma base_left : greedyDeficiency 5984 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
lemma base_right : greedyDeficiency 5985 = 0 := by decide +kernel

lemma infinite_from_period (f : ℕ) (hf : 0 < f)
    (hdiv : ∀ q, 0 < q → q ≤ 5985 → q ∣ f) : Set.Infinite S := by
  apply Set.infinite_of_not_bddAbove
  apply not_bddAbove_iff.mpr
  intro t
  let s := t * f
  have hs : ∀ q, 0 < q → q ≤ 5985 → q ∣ s := fun q hp hl =>
    dvd_mul_of_dvd_right (hdiv q hp hl) t
  have hl := lift_zero 5984 s (by decide) (fun q hp hb => hs q hp (by omega)) base_left
  have hr := lift_zero 5985 s (by decide) hs base_right
  have ht : t ≤ s := Nat.le_mul_of_pos_right t hf
  refine ⟨5984 + s, ?_, by omega⟩
  change 1 ≤ 5984 + s ∧ IsNatSquare _ ∧ IsNatSquare _
  refine ⟨by omega, ⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · simpa using hl
  · rw [show 5984 + s + 1 = 5985 + s by omega]
    simpa using hr

end ConsecutiveDeficiency

theorem OMA.solution : type_of% @OMA.S_oeis_a110278.main := by
  exact ConsecutiveDeficiency.infinite_from_period (Nat.factorial 5985) (Nat.factorial_pos _)
    (fun _ hp hl => Nat.dvd_factorial hp hl)
