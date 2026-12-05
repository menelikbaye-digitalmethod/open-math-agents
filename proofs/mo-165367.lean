import OMAStatements.S_mo_165367

namespace OMA.S_mo_165367

open Classical

/-! Counting and shortcuts. `slot k = (2 k)! * 2 ^ k` bounds pointed Gauss data on
`k` crossings, by packing the sign into an ordering of each pair. -/

def slot (k : ℕ) : ℕ := Nat.factorial (2 * k) * 2 ^ k

lemma choose_one (n : ℕ) : Nat.choose n 1 = n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_zero_right, ih]
    omega

lemma two_mul_pow_le (n : ℕ) (hn : 1 ≤ n) : 2 * n ^ n ≤ (n + 1) ^ n := by
  have hswap : (n + 1) ^ n = (1 + n) ^ n := by
    congr 1
    omega
  rw [hswap, add_pow]
  let f : ℕ → ℕ := fun m => (1 : ℕ) ^ m * n ^ (n - m) * Nat.choose n m
  have h0 : f 0 = n ^ n := by
    simp [f, Nat.choose_zero_right]
  have h1 : f 1 = n ^ n := by
    simp only [f, choose_one, Nat.one_pow, Nat.one_mul]
    rw [← Nat.pow_succ]
    have : Nat.succ (n - 1) = n := by omega
    rw [this]
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [Finset.mem_range] <;> omega
  have hnn : ∀ i ∈ Finset.range (n + 1), i ∉ ({0, 1} : Finset ℕ) → 0 ≤ f i :=
    fun _ _ _ => Nat.zero_le _
  have hle :=
    Finset.sum_le_sum_of_subset_of_nonneg (s := ({0, 1} : Finset ℕ))
      (t := Finset.range (n + 1)) (f := f) hsub hnn
  have hsum2 : ∑ m ∈ ({0, 1} : Finset ℕ), f m = f 0 + f 1 := by
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  have htwo : 2 * n ^ n = n ^ n + n ^ n := by omega
  have h01 : f 0 + f 1 = 2 * n ^ n := by
    rw [h0, h1, ← htwo]
  calc
    2 * n ^ n = f 0 + f 1 := h01.symm
    _ = ∑ m ∈ ({0, 1} : Finset ℕ), f m := hsum2.symm
    _ ≤ ∑ m ∈ Finset.range (n + 1), f m := hle

lemma mul_pow_le (n : ℕ) (hn : 1 ≤ n) :
    (2 * n + 1) * n ^ (2 * n) ≤ (n + 1) ^ (2 * n + 1) := by
  have hbase := two_mul_pow_le n hn
  have hsq : 4 * n ^ (2 * n) ≤ (n + 1) ^ (2 * n) := by
    have hmul := Nat.pow_le_pow_left hbase 2
    have hl : (2 * n ^ n) ^ 2 = 4 * n ^ (2 * n) := by
      rw [Nat.mul_pow]
      have h22 : (2 : ℕ) ^ 2 = 4 := by decide
      have hp : (n ^ n) ^ 2 = n ^ (2 * n) := by
        rw [← Nat.pow_mul]
        congr 1
        omega
      simp [h22, hp]
    have hr : ((n + 1) ^ n) ^ 2 = (n + 1) ^ (2 * n) := by
      rw [← Nat.pow_mul]
      congr 1
      omega
    simpa [hl, hr] using hmul
  have hgrow : (2 * n + 1) * n ^ (2 * n) ≤ 4 * (n + 1) * n ^ (2 * n) := by
    have hc : 2 * n + 1 ≤ 4 * (n + 1) := by omega
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (n ^ (2 * n)) hc
  have hmul2 : 4 * (n + 1) * n ^ (2 * n) ≤ (n + 1) * (n + 1) ^ (2 * n) := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_le_mul_left (n + 1) hsq
  have hpow : (n + 1) * (n + 1) ^ (2 * n) = (n + 1) ^ (2 * n + 1) := by
    have : 2 * n + 1 = Nat.succ (2 * n) := by omega
    rw [← Nat.pow_succ', this]
  calc
    (2 * n + 1) * n ^ (2 * n) ≤ 4 * (n + 1) * n ^ (2 * n) := hgrow
    _ ≤ (n + 1) * (n + 1) ^ (2 * n) := hmul2
    _ = (n + 1) ^ (2 * n + 1) := hpow

lemma fac_two_step (n : ℕ) :
    Nat.factorial (2 * (n + 1)) = (2 * n + 2) * (2 * n + 1) * Nat.factorial (2 * n) := by
  have hA : 2 * (n + 1) = 2 * n + 2 := by omega
  have hB : 2 * n + 2 = (2 * n + 1) + 1 := by omega
  have hC : 2 * n + 1 = (2 * n) + 1 := by omega
  rw [hA]
  have h1 : Nat.factorial (2 * n + 2) = (2 * n + 2) * Nat.factorial (2 * n + 1) := by
    rw [hB, Nat.factorial_succ, ← hB]
  have h2 : Nat.factorial (2 * n + 1) = (2 * n + 1) * Nat.factorial (2 * n) := by
    rw [hC, Nat.factorial_succ, ← hC]
  rw [h1, h2, Nat.mul_assoc]

lemma fac_rearrange (n : ℕ) (_hn : 2 ≤ n) :
    (2 * n + 2) * (2 * n + 1) * (2 ^ (n - 1) * n ^ (2 * n)) =
      2 ^ n * ((n + 1) * ((2 * n + 1) * n ^ (2 * n))) := by
  have h2 : 2 * n + 2 = 2 * (n + 1) := by omega
  have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    calc
      2 * 2 ^ (n - 1) = 2 ^ 1 * 2 ^ (n - 1) := by rw [Nat.pow_one]
      _ = 2 ^ (1 + (n - 1)) := by rw [← Nat.pow_add]
      _ = 2 ^ n := by
        have : 1 + (n - 1) = n := by omega
        rw [this]
  rw [h2]
  calc
    (2 * (n + 1)) * (2 * n + 1) * (2 ^ (n - 1) * n ^ (2 * n))
        = (n + 1) * (2 * n + 1) * n ^ (2 * n) * (2 * 2 ^ (n - 1)) := by ac_rfl
    _ = (n + 1) * (2 * n + 1) * n ^ (2 * n) * 2 ^ n := by rw [hpow]
    _ = 2 ^ n * ((n + 1) * ((2 * n + 1) * n ^ (2 * n))) := by ac_rfl

lemma fac_last (n : ℕ) (hn : 1 ≤ n) :
    (n + 1) * ((2 * n + 1) * n ^ (2 * n)) ≤ (n + 1) ^ (2 * (n + 1)) := by
  have hmul := mul_pow_le n hn
  have hpow : (n + 1) ^ (2 * (n + 1)) = (n + 1) * (n + 1) ^ (2 * n + 1) := by
    have hexp : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [hexp, Nat.pow_succ']
  rw [hpow]
  exact Nat.mul_le_mul_left _ hmul

lemma fac_le (K : ℕ) (hK : 2 ≤ K) : Nat.factorial (2 * K) ≤ 2 ^ (K - 1) * K ^ (2 * K) := by
  induction K, hK using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    calc
      Nat.factorial (2 * (n + 1)) = (2 * n + 2) * (2 * n + 1) * Nat.factorial (2 * n) := fac_two_step n
      _ ≤ (2 * n + 2) * (2 * n + 1) * (2 ^ (n - 1) * n ^ (2 * n)) := by
        apply Nat.mul_le_mul_left
        exact ih
      _ = 2 ^ n * ((n + 1) * ((2 * n + 1) * n ^ (2 * n))) := fac_rearrange n hn
      _ ≤ 2 ^ n * (n + 1) ^ (2 * (n + 1)) := by
        apply Nat.mul_le_mul_left
        exact fac_last n (by omega)

lemma coeff_ge (n : ℕ) (hn : 1 ≤ n) : 24 ≤ 4 * (n + 1) * (2 * n + 1) := by
  have h1 : 2 ≤ n + 1 := by omega
  have h2 : 3 ≤ 2 * n + 1 := by omega
  have hmul : 6 ≤ (n + 1) * (2 * n + 1) := Nat.mul_le_mul h1 h2
  have : 24 ≤ 4 * ((n + 1) * (2 * n + 1)) := by
    simpa using Nat.mul_le_mul_left 4 hmul
  simpa [Nat.mul_assoc] using this

lemma slot_succ (n : ℕ) : slot (n + 1) = 4 * (n + 1) * (2 * n + 1) * slot n := by
  unfold slot
  have hfac := fac_two_step n
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := Nat.pow_succ' ..
  have h2 : 2 * n + 2 = 2 * (n + 1) := by omega
  calc
    Nat.factorial (2 * (n + 1)) * 2 ^ (n + 1)
        = ((2 * n + 2) * (2 * n + 1) * Nat.factorial (2 * n)) * (2 * 2 ^ n) := by
          rw [hfac, hpow]
    _ = (2 * (n + 1)) * (2 * n + 1) * Nat.factorial (2 * n) * (2 * 2 ^ n) := by
          rw [h2, Nat.mul_assoc]
    _ = 4 * (n + 1) * (2 * n + 1) * (Nat.factorial (2 * n) * 2 ^ n) := by
          have h22 : (2 : ℕ) * 2 = 4 := by decide
          calc
            (2 * (n + 1)) * (2 * n + 1) * Nat.factorial (2 * n) * (2 * 2 ^ n)
                = (n + 1) * (2 * n + 1) * Nat.factorial (2 * n) * ((2 * 2) * 2 ^ n) := by ac_rfl
            _ = (n + 1) * (2 * n + 1) * Nat.factorial (2 * n) * (4 * 2 ^ n) := by rw [h22]
            _ = 4 * (n + 1) * (2 * n + 1) * (Nat.factorial (2 * n) * 2 ^ n) := by ac_rfl

lemma sum_slot_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), slot k ≤ 2 * slot n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [slot]
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    have h24 : 24 * slot n ≤ slot (n + 1) := by
      rw [slot_succ]
      exact Nat.mul_le_mul_right _ (coeff_ge n hn)
    have hdiv : 2 * slot n ≤ slot (n + 1) / 12 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 12)]
      have : 2 * slot n * 12 = 24 * slot n := by omega
      rw [this]
      exact h24
    calc
      ∑ k ∈ Finset.range (n + 1), slot k + slot (n + 1)
          ≤ 2 * slot n + slot (n + 1) := Nat.add_le_add_right ih _
      _ ≤ slot (n + 1) / 12 + slot (n + 1) := Nat.add_le_add_right hdiv _
      _ ≤ slot (n + 1) + slot (n + 1) := Nat.add_le_add_right (Nat.div_le_self _ _) _
      _ = 2 * slot (n + 1) := by omega

lemma two_slot_le (K : ℕ) (hK : 2 ≤ K) : 2 * slot K ≤ (2 * K) ^ (2 * K) := by
  have hf := fac_le K hK
  have hrewrite : 2 * slot K = Nat.factorial (2 * K) * 2 ^ (K + 1) := by
    unfold slot
    calc
      2 * (Nat.factorial (2 * K) * 2 ^ K) = Nat.factorial (2 * K) * (2 * 2 ^ K) := by ac_rfl
      _ = Nat.factorial (2 * K) * 2 ^ (K + 1) := by rw [← Nat.pow_succ']
  calc
    2 * slot K = Nat.factorial (2 * K) * 2 ^ (K + 1) := hrewrite
    _ ≤ (2 ^ (K - 1) * K ^ (2 * K)) * 2 ^ (K + 1) := Nat.mul_le_mul_right _ hf
    _ = K ^ (2 * K) * 2 ^ (2 * K) := by
      have hpow : 2 ^ (K - 1) * 2 ^ (K + 1) = 2 ^ (2 * K) := by
        rw [← Nat.pow_add]
        have : K - 1 + (K + 1) = 2 * K := by omega
        rw [this]
      calc
        (2 ^ (K - 1) * K ^ (2 * K)) * 2 ^ (K + 1)
            = K ^ (2 * K) * (2 ^ (K - 1) * 2 ^ (K + 1)) := by ac_rfl
        _ = K ^ (2 * K) * 2 ^ (2 * K) := by rw [hpow]
    _ = (2 * K) ^ (2 * K) := by rw [Nat.mul_comm, ← Nat.mul_pow]

lemma sum_slot_le_gal (K : ℕ) (hK : 2 ≤ K) :
    ∑ i ∈ Finset.range (K + 1), slot i ≤ (2 * K) ^ (2 * K) :=
  (sum_slot_le K (by omega)).trans (two_slot_le K hK)

/-! Gauss data injects into injective endofunctions times one free bit. -/

lemma gauss_eq {k : ℕ} (G H : Gauss k) (hp : G.partner = H.partner)
    (hs : G.sgn = H.sgn) (ha : G.above = H.above) : G = H := by
  cases G
  cases H
  rw [Gauss.mk.injEq]
  exact ⟨hp, hs, ha⟩

def lowSet (G : Gauss k) : Finset (Fin (2 * k)) :=
  Finset.univ.filter fun i => i.val < (G.partner i).val

lemma mem_lowSet (G : Gauss k) (i : Fin (2 * k)) :
    i ∈ lowSet G ↔ i.val < (G.partner i).val := by
  simp [lowSet]

def pairOf (G : Gauss k) (i : Fin (2 * k)) : Finset (Fin (2 * k)) :=
  {i, G.partner i}

def lowRep (G : Gauss k) (i : Fin (2 * k)) : Fin (2 * k) :=
  if i.val < (G.partner i).val then i else G.partner i

lemma lowRep_mem (G : Gauss k) (i : Fin (2 * k)) : lowRep G i ∈ lowSet G := by
  unfold lowRep
  split
  · rename_i hlt
    exact (mem_lowSet G i).mpr hlt
  · rename_i hnot
    have hle : (G.partner i).val ≤ i.val := Nat.le_of_not_lt hnot
    have hne : (G.partner i).val ≠ i.val := by
      intro he
      exact G.partner_ne i (Fin.ext he)
    have hlt : (G.partner i).val < i.val := Nat.lt_of_le_of_ne hle hne
    apply (mem_lowSet G (G.partner i)).mpr
    rw [G.partner_invol]
    exact hlt

lemma mem_pair_lowRep (G : Gauss k) (i : Fin (2 * k)) : i ∈ pairOf G (lowRep G i) := by
  unfold lowRep
  split
  · simp [pairOf]
  · simp [pairOf, G.partner_invol]

lemma not_both_low (G : Gauss k) {i j : Fin (2 * k)}
    (hi : i ∈ lowSet G) (hj : j ∈ lowSet G) (h : i = G.partner j) : False := by
  have hpi : G.partner j ∈ lowSet G := by simpa [h] using hi
  have hjv := (mem_lowSet G j).mp hj
  have hpv := (mem_lowSet G (G.partner j)).mp hpi
  rw [G.partner_invol] at hpv
  omega

lemma pairs_disjoint (G : Gauss k) :
    Set.PairwiseDisjoint (lowSet G : Set (Fin (2 * k))) (pairOf G) := by
  intro a ha b hb hab
  dsimp [Function.onFun]
  rw [Finset.disjoint_iff_ne]
  intro x hx y hy hxy
  simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact hab hxy
  · exact not_both_low G ha hb hxy
  · exact not_both_low G hb ha hxy.symm
  · have h := congrArg G.partner hxy
    simp only [G.partner_invol] at h
    exact hab h

lemma cover (G : Gauss k) : (lowSet G).biUnion (pairOf G) = Finset.univ := by
  ext x
  refine ⟨fun _ => Finset.mem_univ x, fun _ => ?_⟩
  exact Finset.mem_biUnion.mpr ⟨lowRep G x, lowRep_mem G x, mem_pair_lowRep G x⟩

lemma card_lowSet (G : Gauss k) : (lowSet G).card = k := by
  have hcard := Finset.card_biUnion (s := lowSet G) (t := pairOf G) (pairs_disjoint G)
  rw [cover G, Finset.card_univ, Fintype.card_fin] at hcard
  have hp : ∀ u ∈ lowSet G, (pairOf G u).card = 2 :=
    fun u _ => Finset.card_pair (G.partner_ne u).symm
  rw [Finset.sum_const_nat hp] at hcard
  omega

def lowList (G : Gauss k) : List (Fin (2 * k)) := (lowSet G).sort (· ≤ ·)

lemma lowList_length (G : Gauss k) : (lowList G).length = k := by
  simp [lowList, Finset.length_sort, card_lowSet]

def loAt (G : Gauss k) (j : Fin k) : Fin (2 * k) :=
  (lowList G).get ⟨j.val, (lowList_length G).symm ▸ j.isLt⟩

lemma loAt_mem (G : Gauss k) (j : Fin k) : loAt G j ∈ lowSet G := by
  refine (Finset.mem_sort (r := fun x y => x ≤ y)).mp ?_
  unfold loAt
  exact List.get_mem _ _

lemma loAt_inj (G : Gauss k) : Function.Injective (loAt G) := by
  intro i j hij
  unfold loAt at hij
  have hnd : (lowList G).Nodup := (lowSet G).sort_nodup (fun x y => x ≤ y)
  have hidx := (List.Nodup.get_inj_iff hnd).mp hij
  have hval : i.val = j.val :=
    congrArg (fun z : Fin (lowList G).length => z.val) hidx
  exact Fin.ext hval

def seqIdx {k : ℕ} (m : Fin (2 * k)) : Fin k :=
  ⟨m.val / 2, by omega⟩

def evenPos {k : ℕ} (j : Fin k) : Fin (2 * k) :=
  ⟨2 * j.val, by omega⟩

def oddPos {k : ℕ} (j : Fin k) : Fin (2 * k) :=
  ⟨2 * j.val + 1, by omega⟩

lemma even_div {k : ℕ} (j : Fin k) : (evenPos j).val / 2 = j.val := by
  simp [evenPos, Nat.mul_div_cancel_left j.val (by decide : 0 < 2)]

lemma even_mod {k : ℕ} (j : Fin k) : (evenPos j).val % 2 = 0 := by
  simpa [evenPos, Nat.mul_comm] using Nat.mul_mod_left j.val 2

lemma odd_div {k : ℕ} (j : Fin k) : (oddPos j).val / 2 = j.val := by
  simp only [oddPos]
  have h : 2 * j.val + 1 = 1 + j.val * 2 := by omega
  rw [h, Nat.add_mul_div_right 1 j.val (by decide : 0 < 2)]
  simp

lemma odd_mod {k : ℕ} (j : Fin k) : (oddPos j).val % 2 = 1 := by
  simp only [oddPos]
  rw [Nat.mul_add_mod_self_left]

lemma seqIdx_even {k : ℕ} (j : Fin k) : seqIdx (evenPos j) = j := by
  apply Fin.ext
  simp [seqIdx, even_div]

lemma seqIdx_odd {k : ℕ} (j : Fin k) : seqIdx (oddPos j) = j := by
  apply Fin.ext
  simp [seqIdx, odd_div]

def seqFun (G : Gauss k) (m : Fin (2 * k)) : Fin (2 * k) :=
  let j := seqIdx m
  if m.val % 2 = 0 then
    if G.sgn j then G.partner (loAt G j) else loAt G j
  else
    if G.sgn j then loAt G j else G.partner (loAt G j)

lemma seqFun_even (G : Gauss k) (j : Fin k) :
    seqFun G (evenPos j) = if G.sgn j then G.partner (loAt G j) else loAt G j := by
  unfold seqFun
  rw [seqIdx_even, even_mod]
  simp

lemma seqFun_odd (G : Gauss k) (j : Fin k) :
    seqFun G (oddPos j) = if G.sgn j then loAt G j else G.partner (loAt G j) := by
  unfold seqFun
  rw [seqIdx_odd, odd_mod]
  simp

lemma partner_seq_even (G : Gauss k) (j : Fin k) :
    G.partner (seqFun G (evenPos j)) = seqFun G (oddPos j) := by
  cases hs : G.sgn j <;>
    simp [seqFun_even, seqFun_odd, hs, G.partner_invol]

lemma partner_seq_odd (G : Gauss k) (j : Fin k) :
    G.partner (seqFun G (oddPos j)) = seqFun G (evenPos j) := by
  cases hs : G.sgn j <;>
    simp [seqFun_even, seqFun_odd, hs, G.partner_invol]

lemma ite_bool_false {α : Type*} (x y : α) : (if false = true then x else y) = y := by
  simp

lemma ite_bool_true {α : Type*} (x y : α) : (if true = true then x else y) = x := by
  simp

lemma seq_ne (G : Gauss k) (j : Fin k) :
    seqFun G (evenPos j) ≠ seqFun G (oddPos j) := by
  cases hs : G.sgn j
  · rw [seqFun_even, seqFun_odd, hs, ite_bool_false, ite_bool_false]
    exact (G.partner_ne (loAt G j)).symm
  · rw [seqFun_even, seqFun_odd, hs, ite_bool_true, ite_bool_true]
    exact G.partner_ne (loAt G j)

lemma eq_even_or_odd {k : ℕ} (m : Fin (2 * k)) :
    (m.val % 2 = 0 ∧ m = evenPos (seqIdx m)) ∨
      (m.val % 2 = 1 ∧ m = oddPos (seqIdx m)) := by
  have hmod : m.val % 2 = 0 ∨ m.val % 2 = 1 := by
    have hlt := Nat.mod_lt m.val (by decide : 0 < 2)
    omega
  rcases hmod with h0 | h1
  · left
    refine ⟨h0, ?_⟩
    apply Fin.ext
    have hdiv := Nat.div_add_mod m.val 2
    rw [h0, Nat.add_zero] at hdiv
    simp only [evenPos, seqIdx]
    omega
  · right
    refine ⟨h1, ?_⟩
    apply Fin.ext
    have hdiv := Nat.div_add_mod m.val 2
    rw [h1] at hdiv
    simp only [oddPos, seqIdx]
    omega

def block (G : Gauss k) (j : Fin k) : Finset (Fin (2 * k)) :=
  {seqFun G (evenPos j), seqFun G (oddPos j)}

lemma block_eq_pair (G : Gauss k) (j : Fin k) : block G j = pairOf G (loAt G j) := by
  cases hs : G.sgn j
  · rw [block, pairOf, seqFun_even, seqFun_odd, hs, ite_bool_false, ite_bool_false]
  · rw [block, pairOf, seqFun_even, seqFun_odd, hs, ite_bool_true, ite_bool_true]
    exact Finset.pair_comm _ _

lemma block_disjoint (G : Gauss k) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (block G i) (block G j) := by
  rw [block_eq_pair, block_eq_pair]
  simpa [Function.onFun] using
    pairs_disjoint G (loAt_mem G i) (loAt_mem G j) (fun h => hij (loAt_inj G h))

lemma seq_mem_block (G : Gauss k) (m : Fin (2 * k)) :
    seqFun G m ∈ block G (seqIdx m) := by
  rcases eq_even_or_odd m with ⟨_, hm⟩ | ⟨_, hm⟩
  · rw [hm, seqIdx_even]
    exact Finset.mem_insert.mpr (Or.inl rfl)
  · rw [hm, seqIdx_odd]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))

lemma seqIdx_eq_of_seq_eq (G : Gauss k) {a b : Fin (2 * k)}
    (hab : seqFun G a = seqFun G b) : seqIdx a = seqIdx b := by
  by_contra hne
  have hdisj := block_disjoint G hne
  have ha := seq_mem_block G a
  rw [hab] at ha
  exact (Finset.disjoint_left.mp hdisj) ha (seq_mem_block G b)

lemma seqFun_inj (G : Gauss k) : Function.Injective (seqFun G) := by
  intro a b hab
  have hidx := seqIdx_eq_of_seq_eq G hab
  rcases eq_even_or_odd a with ⟨_, ha⟩ | ⟨_, ha⟩ <;>
    rcases eq_even_or_odd b with ⟨_, hb⟩ | ⟨_, hb⟩
  · rw [ha, hb, hidx]
  · rw [ha, hb, hidx] at hab
    exact False.elim (seq_ne G (seqIdx b) hab)
  · rw [ha, hb, ← hidx] at hab
    exact False.elim (seq_ne G (seqIdx a) hab.symm)
  · rw [ha, hb, hidx]

def flipParity {k : ℕ} (m : Fin (2 * k)) : Fin (2 * k) :=
  if m.val % 2 = 0 then oddPos (seqIdx m) else evenPos (seqIdx m)

lemma flip_even {k : ℕ} (j : Fin k) : flipParity (evenPos j) = oddPos j := by
  simp [flipParity, even_mod, seqIdx_even]

lemma flip_odd {k : ℕ} (j : Fin k) : flipParity (oddPos j) = evenPos j := by
  simp [flipParity, odd_mod, seqIdx_odd]

lemma partner_on_seq (G : Gauss k) (m : Fin (2 * k)) :
    G.partner (seqFun G m) = seqFun G (flipParity m) := by
  rcases eq_even_or_odd m with ⟨_, hm⟩ | ⟨_, hm⟩
  · rw [hm, partner_seq_even, flip_even]
  · rw [hm, partner_seq_odd, flip_odd]

lemma seqFun_surj (G : Gauss k) : Function.Surjective (seqFun G) :=
  (Function.Injective.bijective_of_finite (seqFun_inj G)).2

lemma partner_eq_of_seq {k : ℕ} {G H : Gauss k} (h : seqFun G = seqFun H) :
    G.partner = H.partner := by
  funext x
  obtain ⟨m, hm⟩ := seqFun_surj G x
  rw [← hm, partner_on_seq G m, congrFun h m, partner_on_seq H m]
  exact congrFun h (flipParity m)

lemma lowSet_eq_of_partner {k : ℕ} {G H : Gauss k} (h : G.partner = H.partner) :
    lowSet G = lowSet H := by
  simp [lowSet, h]

lemma loAt_eq_of_partner {k : ℕ} {G H : Gauss k} (h : G.partner = H.partner)
    (j : Fin k) : loAt G j = loAt H j := by
  simp [loAt, lowList, lowSet_eq_of_partner h]

lemma sgn_eq_of_seq {k : ℕ} {G H : Gauss k} (hseq : seqFun G = seqFun H)
    (hp : G.partner = H.partner) : G.sgn = H.sgn := by
  funext j
  cases hG : G.sgn j <;> cases hH : H.sgn j
  · rfl
  · have hc := congrFun hseq (evenPos j)
    rw [seqFun_even, seqFun_even, hG, hH, ite_bool_false, ite_bool_true] at hc
    rw [← loAt_eq_of_partner hp j, ← hp] at hc
    exact False.elim ((G.partner_ne (loAt G j)).symm hc)
  · have hc := congrFun hseq (evenPos j)
    rw [seqFun_even, seqFun_even, hG, hH, ite_bool_true, ite_bool_false] at hc
    rw [← loAt_eq_of_partner hp j] at hc
    exact False.elim (G.partner_ne (loAt G j) hc)
  · rfl

noncomputable def encode (k : ℕ) (G : Gauss k) :
    {f : Fin (2 * k) → Fin (2 * k) // Function.Injective f} × (Fin k → Bool) :=
  ⟨⟨seqFun G, seqFun_inj G⟩, G.above⟩

lemma encode_inj (k : ℕ) : Function.Injective (encode k) := by
  intro G H h
  have hseq : seqFun G = seqFun H :=
    congrArg Subtype.val (congrArg Prod.fst h)
  have habove : G.above = H.above := congrArg Prod.snd h
  have hp := partner_eq_of_seq hseq
  exact gauss_eq G H hp (sgn_eq_of_seq hseq hp) habove

noncomputable instance gaussFinite (k : ℕ) : Finite (Gauss k) :=
  Finite.of_injective (encode k) (encode_inj k)

lemma card_injFun (n : ℕ) :
    Nat.card {f : Fin n → Fin n // Function.Injective f} = Nat.factorial n := by
  let e : {f : Fin n → Fin n // Function.Injective f} ≃ Equiv.Perm (Fin n) :=
    { toFun := fun f => Equiv.ofBijective f.1 (Function.Injective.bijective_of_finite f.2)
      invFun := fun σ => ⟨σ, σ.injective⟩
      left_inv := fun f => by
        ext x
        rfl
      right_inv := fun σ => by
        ext x
        rfl }
  rw [Nat.card_congr e, Nat.card_perm, Nat.card_fin]

lemma card_boolFun (k : ℕ) : Nat.card (Fin k → Bool) = 2 ^ k := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]

lemma card_gauss_le (k : ℕ) : Nat.card (Gauss k) ≤ slot k := by
  have hineq := Nat.card_le_card_of_injective (encode k) (encode_inj k)
  rw [Nat.card_prod, card_injFun, card_boolFun] at hineq
  simpa [slot] using hineq

def Bounded (K : ℕ) := {D : Diagram // D.crossings ≤ K}

noncomputable def boundedEquiv (K : ℕ) :
    Bounded K ≃ Σ j : Fin (K + 1), Gauss (j : ℕ) where
  toFun D := ⟨⟨D.1.crossings, Nat.lt_succ_of_le D.2⟩, D.1.data⟩
  invFun p := ⟨⟨p.1.val, p.2⟩, Nat.le_of_lt_succ p.1.isLt⟩
  left_inv D := by
    apply Subtype.ext
    rfl
  right_inv := by
    rintro ⟨⟨n, hn⟩, G⟩
    apply Sigma.ext
    · apply Fin.ext
      rfl
    · exact HEq.rfl

noncomputable instance boundedFinite (K : ℕ) : Finite (Bounded K) :=
  Finite.of_equiv (Σ j : Fin (K + 1), Gauss (j : ℕ)) (boundedEquiv K).symm

lemma card_bounded_eq (K : ℕ) :
    Nat.card (Bounded K) = ∑ j : Fin (K + 1), Nat.card (Gauss (j : ℕ)) := by
  rw [Nat.card_congr (boundedEquiv K), Nat.card_sigma]

lemma card_bounded_le (K : ℕ) (hK : 2 ≤ K) :
    Nat.card (Bounded K) ≤ (2 * K) ^ (2 * K) := by
  rw [card_bounded_eq]
  calc
    ∑ j : Fin (K + 1), Nat.card (Gauss (j : ℕ))
        ≤ ∑ j : Fin (K + 1), slot (j : ℕ) := by
          apply Finset.sum_le_sum
          intro j _
          exact card_gauss_le _
    _ = ∑ i ∈ Finset.range (K + 1), slot i :=
          Fin.sum_univ_eq_sum_range (fun i => slot i) (K + 1)
    _ ≤ (2 * K) ^ (2 * K) := sum_slot_le_gal K hK

lemma length_le_bounded {K : ℕ} {t : List Diagram} (hnd : t.Nodup)
    (hbd : ∀ D ∈ t, D.crossings ≤ K) : t.length ≤ Nat.card (Bounded K) := by
  let f : Fin t.length → Bounded K := fun i => ⟨t.get i, hbd _ (List.get_mem t i)⟩
  have hinj : Function.Injective f := by
    intro i j hij
    exact (List.Nodup.get_inj_iff hnd).mp (congrArg Subtype.val hij)
  simpa [Nat.card_fin] using Nat.card_le_card_of_injective f hinj

/-! Delete the first repeated diagram, so each surviving step is still a step of
the input list. -/

noncomputable def after (a : Diagram) : List Diagram → List Diagram
  | [] => []
  | b :: t => if a = b then t else after a t

lemma after_eq_of_mem {a : Diagram} :
    ∀ {s : List Diagram}, a ∈ s → ∃ p, s = p ++ a :: after a s ∧ a ∉ p
  | [], h => by cases h
  | b :: t, h => by
    by_cases hba : a = b
    · subst hba
      have hafter : after a (a :: t) = t := by
        conv_lhs => unfold after
        rw [if_pos rfl]
      exact ⟨[], by simp [hafter], by simp⟩
    · have ht : a ∈ t := List.mem_of_ne_of_mem hba h
      obtain ⟨p, hp, hnp⟩ := after_eq_of_mem ht
      have hafter : after a (b :: t) = after a t := by
        conv_lhs => unfold after
        rw [if_neg hba]
      refine ⟨b :: p, ?_, ?_⟩
      · have hleft : b :: t = b :: (p ++ a :: after a t) := congrArg (fun l => b :: l) hp
        have hmid : b :: (p ++ a :: after a t) = (b :: p) ++ a :: after a t := by
          simp only [List.cons_append]
        have hright : (b :: p) ++ a :: after a t = (b :: p) ++ a :: after a (b :: t) := by
          rw [← hafter]
        exact hleft.trans (hmid.trans hright)
      · intro hmem
        rcases List.mem_cons.mp hmem with hab | hp
        · exact hba hab
        · exact hnp hp

lemma cons_after_suffix {a : Diagram} {s : List Diagram} (h : a ∈ s) :
    ∃ p, a :: s = p ++ a :: after a s := by
  obtain ⟨q, hq, _⟩ := after_eq_of_mem h
  refine ⟨a :: q, ?_⟩
  have hleft : a :: s = a :: (q ++ a :: after a s) := congrArg (fun l => a :: l) hq
  have hright : a :: (q ++ a :: after a s) = (a :: q) ++ a :: after a s := by
    simp only [List.cons_append]
  exact hleft.trans hright

lemma after_shorter {a : Diagram} {s : List Diagram} (h : a ∈ s) :
    (after a s).length < s.length := by
  obtain ⟨p, hp, _⟩ := after_eq_of_mem h
  have hlen : s.length = p.length + ((after a s).length + 1) := by
    have hs : s.length = (p ++ a :: after a s).length := congrArg List.length hp
    simpa only [List.length_append, List.length_cons] using hs
  omega

lemma isChain_mono {α : Type*} {R S : α → α → Prop} {l : List α}
    (h : ∀ a b, R a b → S a b) : List.IsChain R l → List.IsChain S l := by
  intro c
  induction c with
  | nil => exact List.IsChain.nil
  | singleton x => exact List.IsChain.singleton x
  | cons_cons hr ht ih => exact List.IsChain.cons_cons (h _ _ hr) ih

lemma consecutive_append {p q : List Diagram} {x y : Diagram}
    (h : Consecutive q x y) : Consecutive (p ++ q) x y := by
  obtain ⟨i, hi, hi1⟩ := h
  refine ⟨p.length + i, ?_, ?_⟩
  · rw [List.getElem?_append_right (Nat.le_add_right _ _)]
    simpa [Nat.add_sub_cancel_left] using hi
  · rw [List.getElem?_append_right (by omega)]
    have hsub : p.length + i + 1 - p.length = i + 1 := by omega
    simpa [hsub] using hi1

lemma consecutive_cons {a : Diagram} {s : List Diagram} {x y : Diagram}
    (h : Consecutive s x y) : Consecutive (a :: s) x y := by
  obtain ⟨i, hi, hi1⟩ := h
  refine ⟨i + 1, ?_, ?_⟩
  · simpa [List.getElem?_cons_succ] using hi
  · simpa [List.getElem?_cons_succ] using hi1

lemma consecutive_head {a b : Diagram} {s : List Diagram}
    (hs : s.head? = some b) : Consecutive (a :: s) a b := by
  obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.mp hs
  refine ⟨0, by simp, by simp⟩

lemma isChain_of_suffix {p q t : List Diagram}
    (h : List.IsChain (Consecutive q) t) :
    List.IsChain (Consecutive (p ++ q)) t :=
  isChain_mono (fun _ _ hab => consecutive_append (p := p) hab) h

lemma isChain_of_tail {a : Diagram} {s t : List Diagram}
    (h : List.IsChain (Consecutive s) t) :
    List.IsChain (Consecutive (a :: s)) t :=
  isChain_mono (fun _ _ hab => consecutive_cons hab) h

structure ShortcutOk (l t : List Diagram) : Prop where
  chain : List.IsChain (Consecutive l) t
  nodup : t.Nodup
  head : t.head? = l.head?
  last : t.getLast? = l.getLast?
  mem : ∀ x, x ∈ t → x ∈ l

lemma transferOk {a : Diagram} {s t : List Diagram} (hmem : a ∈ s)
    (ht : ShortcutOk (a :: after a s) t) : ShortcutOk (a :: s) t := by
  obtain ⟨p, hp⟩ := cons_after_suffix hmem
  refine ⟨?_, ht.nodup, ?_, ?_, ?_⟩
  · rw [hp]
    exact isChain_of_suffix ht.chain
  · simp [ht.head, List.head?_cons]
  · rw [ht.last, hp, List.getLast?_append]
    cases hlg : (a :: after a s).getLast? with
    | none =>
      have hempty : a :: after a s = [] := List.getLast?_eq_none_iff.mp hlg
      cases hempty
    | some v => simp [Option.some_or]
  · intro x hx
    have hx' := ht.mem x hx
    have hmemp : x ∈ p ++ a :: after a s := List.mem_append_right p hx'
    rw [← hp] at hmemp
    exact hmemp

lemma consOk {a : Diagram} {s t : List Diagram} (hmem : a ∉ s)
    (ht : ShortcutOk s t) : ShortcutOk (a :: s) (a :: t) := by
  refine ⟨?_, ?_, by simp [List.head?_cons], ?_, ?_⟩
  · cases t with
    | nil => exact List.IsChain.singleton a
    | cons b u =>
      have hb : s.head? = some b := by simpa using ht.head.symm
      exact List.IsChain.cons_cons (consecutive_head hb) (isChain_of_tail ht.chain)
  · have hnot : a ∉ t := fun hx => hmem (ht.mem a hx)
    exact List.nodup_cons.mpr ⟨hnot, ht.nodup⟩
  · cases t with
    | nil =>
      have hs : s = [] := List.getLast?_eq_none_iff.mp ht.last.symm
      simp [hs]
    | cons b u =>
      have hsne : s ≠ [] := by
        intro hs
        have hb := ht.head
        simp [hs] at hb
      simp [List.getLast?_cons_of_ne_nil (by simp : b :: u ≠ []),
        List.getLast?_cons_of_ne_nil hsne, ht.last]
  · intro x hx
    simp at hx
    rcases hx with rfl | hx
    · simp
    · exact List.mem_cons_of_mem a (ht.mem x hx)

noncomputable def shortcutAux : ℕ → List Diagram → List Diagram
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: s =>
      if a ∈ s then shortcutAux n (a :: after a s) else a :: shortcutAux n s

lemma shortcutAux_cons_pos (n : ℕ) (a : Diagram) (s : List Diagram) (h : a ∈ s) :
    shortcutAux (n + 1) (a :: s) = shortcutAux n (a :: after a s) := by
  conv_lhs => unfold shortcutAux
  rw [if_pos h]

lemma shortcutAux_cons_neg (n : ℕ) (a : Diagram) (s : List Diagram) (h : a ∉ s) :
    shortcutAux (n + 1) (a :: s) = a :: shortcutAux n s := by
  conv_lhs => unfold shortcutAux
  rw [if_neg h]

lemma shortcutAux_ok (n : ℕ) (l : List Diagram) (hn : l.length ≤ n) :
    ShortcutOk l (shortcutAux n l) := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil =>
      exact ⟨List.IsChain.nil, List.nodup_nil, rfl, rfl, fun _ hx => by cases hx⟩
    | cons a s =>
      have hlen : 1 ≤ (a :: s).length := by simp [List.length_cons]
      omega
  | succ n ih =>
    cases l with
    | nil =>
      exact ⟨List.IsChain.nil, List.nodup_nil, rfl, rfl, fun _ hx => by cases hx⟩
    | cons a s =>
      by_cases hmem : a ∈ s
      · have hlen : (a :: after a s).length ≤ n := by
          have hlt := after_shorter hmem
          have hn' : s.length + 1 ≤ n + 1 := by
            simpa [List.length_cons] using hn
          have hsle : s.length ≤ n := Nat.le_of_succ_le_succ hn'
          have hsucc : (after a s).length + 1 ≤ s.length := Nat.succ_le_of_lt hlt
          simpa [List.length_cons] using le_trans hsucc hsle
        rw [shortcutAux_cons_pos n a s hmem]
        exact transferOk hmem (ih (a :: after a s) hlen)
      · have hlen : s.length ≤ n := by
          have hn' : s.length + 1 ≤ n + 1 := by
            simpa [List.length_cons] using hn
          exact Nat.le_of_succ_le_succ hn'
        rw [shortcutAux_cons_neg n a s hmem]
        exact consOk hmem (ih s hlen)

noncomputable def shortcut (l : List Diagram) : List Diagram :=
  shortcutAux l.length l

lemma shortcut_ok (l : List Diagram) : ShortcutOk l (shortcut l) :=
  shortcutAux_ok l.length l le_rfl

lemma step_of_consecutive {s : List Diagram} {a b : Diagram}
    (hchain : List.IsChain ReidemeisterStep s) (h : Consecutive s a b) :
    ReidemeisterStep a b := by
  obtain ⟨i, hi, hi1⟩ := h
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hi1', rfl⟩ := List.getElem?_eq_some_iff.mp hi1
  exact List.IsChain.getElem hchain i hi1'

lemma chain_reidemeister {s t : List Diagram}
    (hs : List.IsChain ReidemeisterStep s) (ht : List.IsChain (Consecutive s) t) :
    List.IsChain ReidemeisterStep t :=
  isChain_mono (fun _ _ h => step_of_consecutive hs h) ht

lemma gauss0_eq (G : Gauss 0) : G = trivial.data := by
  apply gauss_eq
  · ext i; exact Fin.elim0 i
  · ext i; exact Fin.elim0 i
  · ext i; exact Fin.elim0 i

lemma eq_trivial_of_zero {D : Diagram} (h : D.crossings = 0) : D = trivial := by
  rcases D with ⟨c, data⟩
  cases c with
  | zero =>
    have hd : data = trivial.data := gauss0_eq data
    cases hd
    rfl
  | succ n =>
    cases h

lemma nodup_same {t : List Diagram} {D0 : Diagram} (hnd : t.Nodup)
    (h : ∀ D ∈ t, D = D0) : t.length ≤ 1 := by
  cases t with
  | nil => simp
  | cons a s =>
    cases s with
    | nil => simp
    | cons b rest =>
      have ha : a = D0 := h a List.mem_cons_self
      have hb : b = D0 := h b (List.mem_cons_of_mem _ List.mem_cons_self)
      have hne : a ≠ b := by
        intro hab
        exact (List.nodup_cons.mp hnd).1 (hab ▸ List.mem_cons_self)
      exact False.elim (hne (ha.trans hb.symm))

lemma step_ne {D E : Diagram} (h : ReidemeisterStep D E)
    (hD : D.crossings ≤ 1) (_hE : E.crossings ≤ 1) : D.crossings ≠ E.crossings := by
  intro heq
  rcases h with h1 | h2 | ⟨_, h3⟩
  · simp [heq, Nat.dist_self] at h1
  · simp [heq, Nat.dist_self] at h2
  · omega

lemma eq_of_flip (a b c : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hab : a ≠ b) (hbc : b ≠ c) : a = c := by
  omega

lemma length_le_three {t : List Diagram} (hchain : List.IsChain ReidemeisterStep t)
    (hnd : t.Nodup) (hbd : ∀ D ∈ t, D.crossings ≤ 1) : t.length ≤ 3 := by
  match t with
  | [] => simp [List.length_nil]
  | _ :: [] =>
    simp only [List.length_cons, List.length_nil]
    decide
  | _ :: _ :: [] =>
    simp only [List.length_cons, List.length_nil]
    decide
  | _ :: _ :: _ :: [] =>
    simp only [List.length_cons, List.length_nil]
    decide
  | a :: b :: c :: d :: rest =>
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hchain
    obtain ⟨hbc, htail2⟩ := List.isChain_cons_cons.mp htail
    obtain ⟨hcd, _⟩ := List.isChain_cons_cons.mp htail2
    have ha : a.crossings ≤ 1 := hbd a List.mem_cons_self
    have hb : b.crossings ≤ 1 := hbd b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc : c.crossings ≤ 1 :=
      hbd c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hd : d.crossings ≤ 1 :=
      hbd d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hnda : a ∉ b :: c :: d :: rest := (List.nodup_cons.mp hnd).1
    have hndb : b ∉ c :: d :: rest :=
      (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    by_cases hz : a.crossings = 0
    · have hac := eq_of_flip a.crossings b.crossings c.crossings ha hb hc
        (step_ne hab ha hb) (step_ne hbc hb hc)
      have hc0 : c.crossings = 0 := by omega
      have haT : a = trivial := eq_trivial_of_zero hz
      have hcT : c = trivial := eq_trivial_of_zero hc0
      exact False.elim (hnda (by
        rw [haT, hcT]
        exact List.mem_cons_of_mem b List.mem_cons_self))
    · have ha1 : a.crossings = 1 := by omega
      have hb0 : b.crossings = 0 := by
        have hne := step_ne hab ha hb
        omega
      have hbdEq := eq_of_flip b.crossings c.crossings d.crossings hb hc hd
        (step_ne hbc hb hc) (step_ne hcd hc hd)
      have hd0 : d.crossings = 0 := by omega
      have hbT : b = trivial := eq_trivial_of_zero hb0
      have hdT : d = trivial := eq_trivial_of_zero hd0
      exact False.elim (hndb (by
        rw [hbT, hdT]
        exact List.mem_cons_of_mem c List.mem_cons_self))

lemma moves_lt (K : ℕ) (t : List Diagram) (hchain : List.IsChain ReidemeisterStep t)
    (hnd : t.Nodup) (hbd : ∀ D ∈ t, D.crossings ≤ K) :
    t.length - 1 < (2 * K) ^ (2 * K) := by
  match K with
  | 0 =>
    have hlen : t.length ≤ 1 :=
      nodup_same hnd fun D hD => eq_trivial_of_zero (by
        have h := hbd D hD
        omega)
    have hsub : t.length - 1 ≤ 0 := by omega
    exact lt_of_le_of_lt hsub (by decide : (0 : ℕ) < (2 * 0) ^ (2 * 0))
  | 1 =>
    have hbd1 : ∀ D ∈ t, D.crossings ≤ 1 := hbd
    have hlen : t.length ≤ 3 := length_le_three hchain hnd hbd1
    have hsub : t.length - 1 ≤ 2 := by omega
    exact lt_of_le_of_lt hsub (by decide : (2 : ℕ) < (2 * 1) ^ (2 * 1))
  | m + 2 =>
    have hK : 2 ≤ m + 2 := by omega
    have hlen : t.length ≤ Nat.card (Bounded (m + 2)) := length_le_bounded hnd hbd
    have hcard := card_bounded_le (m + 2) hK
    have hle : t.length ≤ (2 * (m + 2)) ^ (2 * (m + 2)) := le_trans hlen hcard
    have hpos : 0 < (2 * (m + 2)) ^ (2 * (m + 2)) :=
      Nat.pow_pos_iff.mpr (Or.inl (by omega))
    have hsub : t.length - 1 ≤ (2 * (m + 2)) ^ (2 * (m + 2)) - 1 :=
      Nat.sub_le_sub_right hle 1
    exact lt_of_le_of_lt hsub
      (Nat.sub_lt_of_pos_le (by decide : 0 < 1) (Nat.succ_le_of_lt hpos))

end OMA.S_mo_165367

theorem OMA.solution : type_of% @OMA.S_mo_165367.main := by
  intro K s hchain hbd
  let t := OMA.S_mo_165367.shortcut s
  have hok := OMA.S_mo_165367.shortcut_ok s
  have ht_chain := OMA.S_mo_165367.chain_reidemeister hchain hok.chain
  have ht_bd : ∀ D ∈ t, D.crossings ≤ K := fun D hD => hbd D (hok.mem D hD)
  exact ⟨t, ht_chain, hok.head, hok.last, hok.chain, hok.nodup,
    OMA.S_mo_165367.moves_lt K t ht_chain hok.nodup ht_bd⟩
