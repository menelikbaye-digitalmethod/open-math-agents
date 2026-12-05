import OMAStatements.S_oeis_a047873

-- Reduction oeis-a047873.R1 of the Honaker triangle problem
-- Credit: @perturbedmuffin
-- Keith's suffix bound (OEIS A047873) is optimized at floor(n/3)+1.
-- The long rows are packed into a single interval with one omitted label.
-- The short rows are constructed separately above that interval.

namespace OMA.R_oeis_a047873_R1
open OMA.S_oeis_a047873

/-- Exact maximizer of the explicit lower bound. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    lb n = (t (t n - t (n / 3)) + (n - n / 3 - 1)) / (n - n / 3)

/-- Equal-sum partition with prescribed sizes k+1 through n. The M entries
occupy [1,M+1] with exactly one omitted integer, determined by the sum. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let k := n / 3
    let h := n - k
    let M := t n - t k
    let S := (t M + (h-1)) / h
    ∃ P : ℕ → Finset ℕ,
      (∀ i, k ≤ i → i < n → (P i).card = i+1 ∧
        (∀ v ∈ P i, 0 < v ∧ v ≤ M+1) ∧ (∑ v ∈ P i, v) = S) ∧
      ∀ i j, k ≤ i → i < n → k ≤ j → j < n → i ≠ j → Disjoint (P i) (P j)

lemma row_size_sum (k : ℕ) : (∑ i ∈ Finset.range k, (i+1)) = t k := by
  have h := Finset.sum_range_succ' (fun i : ℕ => i) k
  simp only [add_zero] at h
  rw [← h, Finset.sum_range_id]
  simp [t, Nat.mul_comm]

lemma positive_entries_sum (T : Finset ℕ) (hpos : ∀ a ∈ T, 0 < a) :
    t T.card ≤ ∑ a ∈ T, a := by
  rw [← row_size_sum]
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a T hlt ih =>
    have ha : a ∉ T := fun ha => lt_irrefl a (hlt a ha)
    have hT : ∀ z ∈ T, 0 < z := fun z hz => hpos z (Finset.mem_insert_of_mem hz)
    have hsub : T ⊆ Finset.Ico 1 a := fun z hz => Finset.mem_Ico.mpr ⟨hT z hz, hlt z hz⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hc
    have hpa := hpos a (Finset.mem_insert_self _ _)
    specialize ih hT
    rw [Finset.card_insert_of_notMem ha, Finset.sum_range_succ, Finset.sum_insert ha]
    omega

lemma honaker_lower (n s : ℕ) (hn : 2 ≤ n) (hs : IsHonaker n s) : lb n ≤ s := by
  classical
  obtain ⟨f, hinj, hpos, hrows⟩ := hs
  unfold lb
  apply Finset.sup_le
  intro r hr
  obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hr
  let rows := Finset.Ico (r - 1) n
  let S : Finset (Σ _i : ℕ, ℕ) := rows.sigma fun i => Finset.range (i+1)
  let g : (Σ _i : ℕ, ℕ) → ℕ := fun z => f (z.1,z.2)
  have hcells {q : Σ _i : ℕ, ℕ} (hq : q ∈ S) : (q.1,q.2) ∈ cells n := by
    obtain ⟨hi, hj⟩ := Finset.mem_sigma.mp hq
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), (Finset.mem_Ico.mp hi).2⟩
  have hgi : Set.InjOn g S := by
    intro q hq z hz he
    have hc := hinj (hcells hq) (hcells hz) he
    rcases q with ⟨i,j⟩
    rcases z with ⟨i',j'⟩
    simpa using hc
  have hbound := positive_entries_sum (S.image g) (by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
    exact hpos _ (hcells hq))
  rw [Finset.card_image_of_injOn hgi, Finset.sum_image hgi] at hbound
  have hc : S.card = t n - t (r-1) := by
    have hi := Finset.sum_range_add_sum_Ico (fun i : ℕ => i+1) (show r-1 ≤ n by omega)
    rw [row_size_sum, row_size_sum] at hi
    simp only [S, rows, Finset.card_sigma, Finset.card_range]
    omega
  have ht : (∑ q ∈ S, g q) = (n-r+1)*s := by
    dsimp only [S]
    rw [Finset.sum_sigma]
    have hrow (i) (hi : i ∈ rows) : (∑ j ∈ Finset.range (i+1), g ⟨i,j⟩) = s :=
      hrows i (Finset.mem_Ico.mp hi).2
    rw [Finset.sum_congr rfl hrow]
    have hh : n - (r - 1) = n - r + 1 := by omega
    simp [rows, hh]
  rw [hc, ht] at hbound
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul, Nat.mul_comm s]
  omega

lemma double_tri (n : ℕ) : 2 * t n = n*(n+1) := by
  exact Nat.mul_div_cancel' ((even_iff_two_dvd.mp (Nat.even_mul_succ_self n)))

lemma dense_room (n : ℕ) (hn : 2 ≤ n) :
    let k := n / 3
    let h := n - k
    let M := t n - t k
    let S := (t M + (h-1)) / h
    k^2 ≤ M+1 ∧ k*((M+1)+1) + t k ≤ S := by
  by_cases hsmall : n < 15
  · interval_cases n <;> decide
  intro k h M S
  have hk : 5 ≤ k := by dsimp [k]; omega
  have hn3 : 3*k ≤ n := by dsimp [k]; omega
  have hh : 0 < h := by dsimp [h]; omega
  have hhk : 2*k ≤ h := by dsimp [h]; omega
  have hsub : n = h+k := by dsimp [h]; omega
  have hmono : t k ≤ t n := by
    have hp := Nat.mul_le_mul (show k ≤ n by omega) (show k+1 ≤ n+1 by omega)
    have := double_tri k
    have := double_tri n
    omega
  have hMsub : t n = M+t k := by dsimp [M]; omega
  have hM : 2*M = h*(n+k+1) := by
    have he := congrArg (fun x : ℕ => x * (n+k+1)) hsub
    nlinarith [double_tri k, double_tri n, hMsub]
  have hM1 : h*(4*k+1) ≤ 2*M := by rw [hM]; exact Nat.mul_le_mul_left _ (by omega)
  have hM2 : 4*k^2 + k ≤ M := by
    nlinarith [Nat.mul_le_mul_right (4*k+1) hhk]
  have hMk : 8*k+4*t k ≤ M := by
    nlinarith [double_tri k, Nat.mul_le_mul_right k (show 9 ≤ 2*k by omega)]
  refine ⟨by omega, ?_⟩
  have hp : h * (k*((M+1)+1) + t k) ≤ t M := by
    nlinarith [double_tri M, Nat.mul_le_mul_right M hM1,
      Nat.mul_le_mul_left h hMk]
  dsimp [S]
  exact (Nat.le_div_iff_mul_le hh).mpr (by nlinarith)

lemma upper_packets {k B s : ℕ} (hB : k^2 ≤ B) (hs : k*(B+1)+t k ≤ s) :
    ∃ f : ℕ × ℕ → ℕ, Set.InjOn f (cells k) ∧ (∀ q ∈ cells k, B < f q) ∧
      ∀ i < k, ∑ j ∈ Finset.range (i+1), f (i,j) = s := by
  let a (i : ℕ) := (s - t i) / (i+1)
  let e (i : ℕ) := (s - t i) % (i+1)
  let f (q : ℕ × ℕ) := a q.1 + q.2 + if q.2 = q.1+1 - e q.1 then e q.1 else 0
  have ht {i j : ℕ} (hij : i ≤ j) : t i ≤ t j :=
    Nat.div_le_div_right (Nat.mul_le_mul hij (by omega))
  have hti {i : ℕ} (hi : i < k) : t i ≤ s := by
    have := ht hi.le
    omega
  have ha {i : ℕ} (hi : i < k) : B + 1 ≤ a i := by
    apply (Nat.le_div_iff_mul_le (by omega)).2
    have hh := Nat.mul_le_mul_right (B+1) (show i+1 ≤ k by omega)
    have := ht hi.le
    rw [Nat.mul_comm (B+1)]
    omega
  have he (i : ℕ) : e i < i+1 := Nat.mod_lt _ (by omega)
  have hdecomp {i : ℕ} (hi : i < k) : (i+1) * a i + e i + t i = s := by
    have hh := Nat.mod_add_div (s - t i) (i+1)
    change (i+1) * ((s - t i) / (i+1)) + ((s - t i) % (i+1)) + t i = s
    have := hti hi
    omega
  have hsep {i j : ℕ} (hij : i < j) (hj : j < k) : a j + j+1 < a i := by
    apply (Nat.le_div_iff_mul_le (by omega)).2
    have hprod : (i+1)*(j+2) ≤ k^2 := calc
      _ ≤ j*(j+2) := Nat.mul_le_mul_right _ hij
      _ ≤ (j+1)^2 := by nlinarith
      _ ≤ k^2 := Nat.pow_le_pow_left (by omega) _
    have had := ha hj
    have hh := Nat.mul_le_mul_right (a j) (show i+2 ≤ j+1 by omega)
    have hjd := hdecomp hj
    have htt := ht hij.le
    have := hti (hij.trans hj)
    have haux : (a j + j + 1 + 1) * (i+1) + t i ≤ s := by nlinarith
    change (a j + j + 1 + 1) * (i+1) ≤ s - t i
    omega
  have hinterval {i l : ℕ} (hl : l ≤ i) : a i ≤ f (i,l) ∧ f (i,l) ≤ a i + i+1 := by
    dsimp [f]
    split <;> have := he i <;> omega
  refine ⟨f, ?_, ?_, ?_⟩
  · rintro ⟨i,l⟩ ⟨hl, hi⟩ ⟨j,p⟩ ⟨hp, hj⟩ h
    change l ≤ i at hl
    change i < k at hi
    change p ≤ j at hp
    change j < k at hj
    have hli := hinterval hl
    have hpj := hinterval hp
    obtain hlt | rfl | hgt := lt_trichotomy i j
    · have := hsep hlt hj
      omega
    · have := he i
      dsimp only [f] at h
      split at h <;> split at h <;> congr 1 <;> omega
    · have := hsep hgt hi
      omega
  · rintro ⟨i,l⟩ ⟨hl,hi⟩
    exact lt_of_lt_of_le (ha hi) (hinterval hl).1
  · intro i hi
    have hsum : (∑ j ∈ Finset.range (i+1), if j = i+1-e i then e i else 0) = e i := by
      obtain he0 | he0 := Nat.eq_zero_or_pos (e i)
      · simp [he0]
      · have := he i
        have hmem : i+1-e i ∈ Finset.range (i+1) := Finset.mem_range.mpr (by omega)
        simp [hmem]
    have htri : (∑ j ∈ Finset.range (i+1), j) = t i := by
      simp [Finset.sum_range_id, t, Nat.mul_comm]
    have hbase : (∑ j ∈ Finset.range (i+1), (a i + j)) = (i+1) * a i + t i := by
      rw [Finset.sum_add_distrib (f := fun _ => a i) (g := fun j => j)]
      simp [htri]
    simp only [f, Finset.sum_add_distrib, hsum, hbase]
    have := hdecomp hi
    omega

lemma join_packets {n k B S : ℕ}
    (upper : ∃ g : ℕ × ℕ → ℕ, Set.InjOn g (cells k) ∧
      (∀ q ∈ cells k, B < g q) ∧ ∀ i < k, ∑ j ∈ Finset.range (i+1), g (i,j) = S)
    (P : ℕ → Finset ℕ)
    (bounds : ∀ i, k ≤ i → i < n → (P i).card = i+1 ∧
      (∀ v ∈ P i, 0 < v ∧ v ≤ B) ∧ (∑ v ∈ P i, v) = S)
    (dis : ∀ i j, k ≤ i → i < n → k ≤ j → j < n → i ≠ j → Disjoint (P i) (P j)) :
    IsHonaker n S := by
  classical
  obtain ⟨g, hg, htop, hgs⟩ := upper
  let row (i j : ℕ) := if hj : j < (P i).card then (P i).orderEmbOfFin rfl ⟨j,hj⟩ else 0
  have entry {i j : ℕ} (hi : k ≤ i) (hin : i < n) (hj : j ≤ i) : row i j ∈ P i := by
    have hz : j < (P i).card := by rw [(bounds i hi hin).1]; omega
    simp [row, hz]
  let f (q : ℕ × ℕ) := if q.1 < k then g q else row q.1 q.2
  refine ⟨f, ?_, ?_, ?_⟩
  · rintro ⟨i,a⟩ ⟨ha,hi⟩ ⟨j,b⟩ ⟨hb,hj⟩ eq
    change (if i < k then _ else _) = (if j < k then _ else _) at eq
    by_cases ik : i < k <;> by_cases jk : j < k
    · simpa [ik, jk] using hg (show (i,a) ∈ cells k from ⟨ha, ik⟩)
        (show (j,b) ∈ cells k from ⟨hb, jk⟩) (by simpa [ik,jk] using eq)
    · have low := ((bounds j (by omega) hj).2.1 _ (entry (by omega) hj hb)).2
      change row j b ≤ B at low
      have high := htop (i,a) ⟨ha,ik⟩
      simp [ik,jk] at eq
      omega
    · have low := ((bounds i (by omega) hi).2.1 _ (entry (by omega) hi ha)).2
      change row i a ≤ B at low
      have high := htop (j,b) ⟨hb,jk⟩
      simp [ik,jk] at eq
      omega
    · simp [ik,jk] at eq
      have ra := entry (by omega) hi ha
      have rb := entry (by omega) hj hb
      by_cases hij : i = j
      · subst j
        have ac : a < (P i).card := by rw [(bounds i (by omega) hi).1]; omega
        have bc : b < (P i).card := by rw [(bounds i (by omega) hi).1]; omega
        simp only [row, dif_pos ac, dif_pos bc] at eq
        exact Prod.ext rfl (congrArg Fin.val (((P i).orderEmbOfFin rfl).injective eq))
      · exact (Finset.disjoint_left.mp (dis i j (by omega) hi (by omega) hj hij) ra (eq ▸ rb)).elim
  · rintro ⟨i,j⟩ ⟨hj,hi⟩
    by_cases ik : i < k
    · have := htop (i,j) ⟨hj,ik⟩
      simp [f, ik]
      omega
    · simpa [f,ik] using ((bounds i (by omega) hi).2.1 _ (entry (by omega) hi hj)).1
  · intro i hi
    by_cases ik : i < k
    · simpa [f, ik] using hgs i ik
    · have hc := (bounds i (by omega) hi).1
      simp only [f, if_neg ik]
      rw [← hc, ← Fin.sum_univ_eq_sum_range]
      simp only [row, Fin.is_lt, dif_pos]
      calc
        _ = ∑ x ∈ Finset.univ.map ((P i).orderEmbOfFin rfl).toEmbedding, x := by rw [Finset.sum_map]; rfl
        _ = S := by rw [Finset.map_orderEmbOfFin_univ]; exact (bounds i (by omega) hi).2.2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a047873.main := by
  intro hPeak hPack n hn
  let k := n / 3
  let M := t n - t k
  let S := (t M + (n-k-1)) / (n-k)
  obtain ⟨P, bounds, dis⟩ := hPack n hn
  obtain ⟨hB, hs⟩ := dense_room n hn
  have feasible : IsHonaker n S := join_packets (upper_packets hB hs) P bounds dis
  have hval : lb n = S := hPeak n hn
  have hnon : ({s | IsHonaker n s} : Set ℕ).Nonempty := ⟨S, feasible⟩
  exact le_antisymm ((Nat.sInf_le feasible).trans hval.ge)
    (honaker_lower n _ hn (Nat.sInf_mem hnon))

end OMA.R_oeis_a047873_R1
