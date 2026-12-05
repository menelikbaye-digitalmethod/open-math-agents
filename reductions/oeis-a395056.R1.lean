import OMAStatements.S_oeis_a395056

/-!
STATUS: PARTIAL

# Prime omissions in Gordon's prefixes

Source: https://oeis.org/A395056 (Ron Gordon).

The finite distinct-prime input corresponds to the minimal Goldbach computation of
Oliveira e Silva, Herzog and Pardi (2014). The infinite odd-prime input is
stated with an explicit threshold and an explicit upper bound on each summand.
The general ternary Goldbach theorem alone does not give that bound.
-/

namespace OMA.R_oeis_a395056_R1

open OMA.S_oeis_a395056 Finset

theorem prefix_succ (k : ℕ) : (∑ i ∈ range (k+1), h i) = (∑ i ∈ range k, h i) + h k := sum_range_succ _ _

theorem h_strict : StrictMono h := by
  apply strictMono_nat_of_lt_succ
  intro i
  cases i with
  | zero => simp [h]
  | succ i => exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)

theorem h_pos (i : ℕ) : 0 < h i :=
  lt_of_lt_of_le (show 0<h 0 by decide) (h_strict.monotone (Nat.zero_le i))

theorem prefix_strict : StrictMono (fun k : ℕ => ∑ i ∈ range k, h i) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [prefix_succ]
  exact Nat.lt_add_of_pos_right (h_pos k)

theorem first_prefix {n : ℕ} (hn : 0 < n) :
    ∃ j : ℕ, (∑ i ∈ range j, h i) < n ∧ n ≤ (∑ i ∈ range (j+1), h i) := by
  classical
  have bound : ∃ k, n ≤ (∑ i ∈ range k, h i) := ⟨n, prefix_strict.id_le n⟩
  cases e : Nat.find bound with
  | zero =>
    have h := Nat.find_spec bound
    rw [e] at h
    simp at h
    omega
  | succ j =>
    refine ⟨j,?_,e ▸ Nat.find_spec bound⟩
    exact lt_of_not_ge (Nat.find_min bound (show j<Nat.find bound by omega))

theorem deficit_lt {j n : ℕ} (lo : (∑ i ∈ range j, h i) < n) : (∑ i ∈ range (j+1), h i)-n < h j := by
  rw [prefix_succ]
  have := h_pos j
  omega

private theorem idx_left {v : ℕ} (hv : v=1 ∨ v.Prime) : h ((if v = 1 then 0 else Nat.count Nat.Prime v + 1)) = v := by
  rcases hv with rfl | pv
  · simp [h]
  · simp [pv.ne_one,h,Nat.nth_count pv]

theorem indices_of_values {j : ℕ} (D : Finset ℕ)
    (hv : ∀ v ∈ D, (v=1 ∨ v.Prime) ∧ v ≤ h j) :
    ∃ U ⊆ range (j+1), U.card ≤ D.card ∧ ∑ i ∈ U, h i = ∑ v ∈ D, v := by
  refine ⟨D.image (fun v : ℕ => if v=1 then 0 else Nat.count Nat.Prime v + 1),?_,card_image_le,?_⟩
  · intro i hi
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hi
    have := (h_strict.le_iff_le).mp ((idx_left (hv v hv').1).trans_le (hv v hv').2)
    exact mem_range.mpr (by omega)
  · rw [sum_image]
    · exact sum_congr rfl (fun v hm => idx_left (hv v hm).1)
    · intro x hx y hy he
      calc x = h ((if x = 1 then 0 else Nat.count Nat.Prime x + 1)) := (idx_left (hv x hx).1).symm
           _ = h ((if y = 1 then 0 else Nat.count Nat.Prime y + 1)) := congrArg h he
           _ = y := idx_left (hv y hy).1

theorem omit_deficit {n j : ℕ} (hn : n ≤ (∑ i ∈ range (j+1), h i)) {D : Finset ℕ}
    (hc : D.card ≤ 3) (hv : ∀ v ∈ D, (v=1 ∨ v.Prime) ∧ v ≤ h j)
    (hs : ∑ v ∈ D, v = (∑ i ∈ range (j+1), h i)-n) : ∃ k : ℕ, ∃ S ⊆ range k, S.card ≤ 3 ∧ ∑ i ∈ range k \ S, h i = n := by
  obtain ⟨U,hsub,hcard,hu⟩ := indices_of_values D hv
  refine ⟨j+1,U,hsub,hcard.trans hc,?_⟩
  have hi := sum_sdiff (f:=h) hsub
  change _ + _ = (∑ i ∈ range (j+1), h i) at hi
  omega
private theorem small_witness (d : ℕ) (h : d<8) :
    ∃ D : Finset ℕ, D.card≤3 ∧ (∀ v ∈ D, (v=1 ∨ v.Prime) ∧ v≤d) ∧ ∑ v ∈ D, v = d := by
  interval_cases d
  · exact ⟨∅,by decide⟩
  · exact ⟨{1},by decide⟩
  · exact ⟨{2},by decide⟩
  · exact ⟨{3},by decide⟩
  · exact ⟨{1,3},by decide⟩
  · exact ⟨{5},by decide⟩
  · exact ⟨{1,5},by decide⟩
  · exact ⟨{7},by decide⟩

theorem bounded_witness {B d : ℕ} (gold : ∀ m : ℕ, 8 ≤ m → m ≤ B → Even m →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p+q=m) (hd : d≤B) :
    ∃ D : Finset ℕ, D.card≤3 ∧ (∀ v ∈ D, (v=1 ∨ v.Prime) ∧ v≤d) ∧ ∑ v ∈ D, v = d := by
  by_cases small : d<8
  · exact small_witness d small
  rcases Nat.even_or_odd d with he | ho
  · obtain ⟨p,q,hp,hq,hpq,eq⟩ := gold d (by omega) hd he
    refine ⟨{p,q},?_,?_,?_⟩
    · exact (card_insert_le ..).trans (by simp)
    · intro v hv
      rcases mem_insert.mp hv with rfl|h
      · exact ⟨Or.inr hp,by omega⟩
      · have := mem_singleton.mp h; subst v; exact ⟨Or.inr hq,by omega⟩
    · simp [hpq,eq]
  · obtain ⟨s,hs⟩ := ho
    obtain ⟨p,q,hp,hq,hpq,eq⟩ := gold (2*s) (by omega) (by omega) ⟨s,by omega⟩
    refine ⟨{1,p,q},?_,?_,?_⟩
    · exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))
    · intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl
      · exact ⟨Or.inl rfl,by omega⟩
      · exact ⟨Or.inr hp,by omega⟩
      · exact ⟨Or.inr hq,by omega⟩
    · simp [hpq,Ne.symm hp.ne_one,Ne.symm hq.ne_one]
      omega

theorem of_small_deficit {n j B : ℕ} (gold : ∀ m : ℕ, 8 ≤ m → m ≤ B → Even m →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p+q=m) (lo : (∑ i ∈ range j, h i)<n)
    (hi : n≤(∑ i ∈ range (j+1), h i)) (sm : (∑ i ∈ range (j+1), h i)-n≤B) : ∃ k : ℕ, ∃ S ⊆ range k, S.card ≤ 3 ∧ ∑ i ∈ range k \ S, h i = n := by
  obtain ⟨D,hD,hv,hs⟩ := bounded_witness gold sm
  exact omit_deficit hi hD (fun v hm => ⟨(hv v hm).1, (hv v hm).2.trans (deficit_lt lo).le⟩) hs

/-- The prefix comprises 1 followed by precisely the primes at most B. -/
theorem through_prime_prefix {B n : ℕ} (hB : 1≤B) (gold : ∀ m : ℕ, 8 ≤ m → m ≤ B → Even m →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p+q=m)
    (hn : 2≤n) (hbound : n≤(∑ i ∈ range (Nat.primeCounting B+1), h i)) : ∃ k : ℕ, ∃ S ⊆ range k, S.card ≤ 3 ∧ ∑ i ∈ range k \ S, h i = n := by
  obtain ⟨j,lo,hi⟩ := first_prefix (show 0<n by omega)
  have hle : j < Nat.primeCounting B+1 := prefix_strict.lt_iff_lt.mp (lo.trans_le hbound)
  have hj : h j ≤ B := by
    cases j with
    | zero => exact hB
    | succ i =>
      have ii : i < Nat.count Nat.Prime (B+1) := by change i+1 < Nat.count Nat.Prime (B+1)+1 at hle; omega
      exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count ii)
  exact of_small_deficit gold lo hi ((deficit_lt lo).le.trans hj)
private theorem large_odd_deficit {n j B m : ℕ} (tri : ∀ m : ℕ, B < m → Odd m →
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
    p + q + r = m ∧ 2 * p ≤ m + 1 ∧ 2 * q ≤ m + 1 ∧ 2 * r ≤ m + 1)
    (hi : n≤(∑ i ∈ range (j+1), h i)) (me : m=(∑ i ∈ range (j+1), h i)-n) (hm : B < m)
    (odd : Odd m) (cap : m+1≤2*h j+1) : ∃ k : ℕ, ∃ S ⊆ range k, S.card ≤ 3 ∧ ∑ i ∈ range k \ S, h i = n := by
  obtain ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr,sum,hp',hq',hr'⟩ := tri m hm odd
  apply omit_deficit (D:={p,q,r}) hi
  · exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))
  · intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨Or.inr hp,by omega⟩
    · exact ⟨Or.inr hq,by omega⟩
    · exact ⟨Or.inr hr,by omega⟩
  · simp [hpq,hpr,hqr]
    omega

theorem all_omissions {B : ℕ} (hB : 8≤B) (gold : ∀ m : ℕ, 8 ≤ m → m ≤ B → Even m →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p+q=m) (tri : ∀ m : ℕ, B < m → Odd m →
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
    p + q + r = m ∧ 2 * p ≤ m + 1 ∧ 2 * q ≤ m + 1 ∧ 2 * r ≤ m + 1) :
    type_of% @OMA.S_oeis_a395056.main := by
  intro n hn
  obtain ⟨j,lo,hi⟩ := first_prefix (show 0<n by omega)
  let d := (∑ i ∈ range (j+1), h i)-n
  have hd : d<h j := deficit_lt lo
  by_cases sm : d≤B
  · exact of_small_deficit gold lo hi sm
  rcases Nat.even_or_odd d with he | ho
  · let q := h (j+1)
    have prime : q.Prime := Nat.prime_nth_prime j
    have dq : d < q := hd.trans (h_strict (Nat.lt_succ_self j))
    have odd : Odd q := prime.odd_of_ne_two (by omega)
    have step : (∑ i ∈ range ((j+1)+1), h i) = (∑ i ∈ range (j+1), h i)+q := prefix_succ _
    have diff : d+q = (∑ i ∈ range ((j+1)+1), h i)-n := by
      dsimp [d]
      omega
    exact large_odd_deficit (j:=j+1) tri (by omega) diff (by omega) (he.add_odd odd) (by dsimp [q] at *; omega)
  · exact large_odd_deficit tri hi rfl (by omega) ho (by omega)

def H1 : Prop := ∀ m : ℕ, 8 ≤ m → m ≤ 4000000000000000000 → Even m →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p+q=m

def H2 : Prop := ∀ m : ℕ, 4000000000000000000 < m → Odd m →
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
    p + q + r = m ∧ 2 * p ≤ m + 1 ∧ 2 * q ≤ m + 1 ∧ 2 * r ≤ m + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395056.main := by
  intro gold tri
  exact all_omissions (B := 4000000000000000000) (by decide) gold tri

end OMA.R_oeis_a395056_R1
