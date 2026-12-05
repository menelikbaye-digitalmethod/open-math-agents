import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H1_R1

/-!
For rows `2^e+s`, expand each falling factorial in powers of `2^e`.
For `k ≤ min 8 (s+1)` its coefficients are nonnegative and bounded by
`(s+1)^8`. After the blocks separate, all these columns have a common
period of 24 in the exponent. At each fixed offset the second hypothesis
therefore needs at most 24 explicit tests of the low columns to find the
residue classes on which a higher column is needed. The finite table below
eliminates all odd offsets through 41 for every eligible exponent.
-/

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H1_R1_H1_R2

open OeisA249609 OMA.R_OeisA249609_conjecture_R1_H2_R1_H1_R1

private def evalWord (cs : List ℕ) (x : ℕ) : ℕ := cs.foldr (fun a v => v*x+a) 0

private def multiplyLinear (u carry : ℕ) : List ℕ → List ℕ
  | [] => [carry]
  | a :: cs => (u*a+carry) :: multiplyLinear u a cs

private theorem eval_linear (u x : ℕ) (cs : List ℕ) (carry : ℕ) :
    evalWord (multiplyLinear u carry cs) x = (x+u)*evalWord cs x+carry := by
  induction cs generalizing carry with
  | nil => simp [evalWord, multiplyLinear]
  | cons a cs ih =>
    change evalWord (multiplyLinear u a cs) x*x+(u*a+carry) = (x+u)*(evalWord cs x*x+a)+carry
    rw [ih]
    ring

private def coeffs (s : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k+1 => multiplyLinear (s-k) 0 (coeffs s k)

private theorem eval_coeffs (s x k : ℕ) (hk : k ≤ s+1) :
    evalWord (coeffs s k) x = (x+s).descFactorial k := by
  induction k with
  | zero => simp [coeffs, evalWord]
  | succ k ih =>
    simp only [coeffs, eval_linear, Nat.add_zero, Nat.descFactorial_succ, ih (by omega)]
    rw [show x+s-k=x+(s-k) by omega]

private theorem coeff_le (cs : List ℕ) (a : ℕ) (ha : a ∈ cs) : a ≤ evalWord cs 1 := by
  induction cs with
  | nil => simp at ha
  | cons b bs ih =>
    change a ≤ evalWord bs 1 * 1 + b
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := ih h
      omega

private theorem fold_blocks (cs : List ℕ) (w t : ℕ) :
    (cs.map (fun a => (false,a))).foldr
      (fun s v => (v*2^w+(if s.1 then 2^w-1 else 0))*2^t+s.2) 0 = evalWord cs (2^(w+t)) := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    simp only [List.map_cons, List.foldr_cons, Bool.false_eq_true, if_false, Nat.add_zero, ih]
    change _ = evalWord cs (2^(w+t))*2^(w+t)+a
    rw [pow_add, Nat.mul_assoc]

/-- Bit width that keeps the coefficients of each of the first eight falling factorials apart. -/
private def width (s : ℕ) := Nat.log 2 ((s+1)^8)+1

/-- The common exponent representative for the low-column tests. -/
private def representative (s e : ℕ) := (e-width s)%24+width s

private theorem low_period (s e k : ℕ) (hk : k ≤ min 8 (s+1)) (he : width s ≤ e) :
    isEvil ((2^e+s).choose k) = true ↔ isEvil ((2^(representative s e)+s).choose k) = true := by
  let dz : List (ℕ × ℕ) := [(1,0),(1,0),(1,1),(3,1),(3,3),(15,3),(45,4),(315,4),(315,7)]
  have table : ∀ i : Fin 9, let p := dz[i.val]!; 0 < p.1 ∧ 2^12%p.1=1%p.1 ∧ i.val.factorial=p.1*2^p.2 := by decide +kernel
  have hk8 := (le_min_iff.mp hk).1
  have hks := (le_min_iff.mp hk).2
  obtain ⟨hd, hm, hf⟩ := table ⟨k, by omega⟩
  let p := dz[k]!
  have bound (a : ℕ) (ha : a ∈ coeffs s k) : a < 2^(width s) := by
    calc
      a ≤ evalWord (coeffs s k) 1 := coeff_le _ _ ha
      _ = (s+1).descFactorial k := by rw [eval_coeffs _ _ _ hks, Nat.add_comm 1 s]
      _ ≤ (s+1)^k := Nat.descFactorial_le_pow _ _
      _ ≤ (s+1)^8 := Nat.pow_le_pow_right (by omega) hk8
      _ < _ := Nat.lt_pow_succ_log_self (by decide) _
  have test (v : ℕ) (hv : width s ≤ v) := rowPeriodic (fun i => 2^i+s)
    (a:=v) (k:=k) (t:=width s) (l:=12) (d:=p.1) (z:=p.2)
    (ds:=(coeffs s k).map (fun a => (false,a))) hv hd hm (by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
      exact bound a ha) (fun w => (fold_blocks _ _ _).trans (eval_coeffs _ _ _ hks)) hf
  have hr : width s ≤ representative s e := by unfold representative; omega
  apply (test e he).trans
  have h := test (representative s e) hr
  unfold representative at h ⊢
  simpa only [Nat.add_sub_cancel, Nat.reduceAdd, Nat.mod_mod] using h.symm

/-- Four bits per input byte store its binary weight. The next lemma checks every entry. -/
private def byteOnes (b : ℕ) : ℕ :=
  (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*b)) % 16

private theorem byte_spec : ∀ b : Fin 256, byteOnes b.val = (Nat.digits 2 b.val).count 1 := by
  decide +kernel

private def popBytes : ℕ → ℕ → ℕ
  | 0, n => (Nat.digits 2 n).count 1
  | k+1, n => if n=0 then 0 else popBytes k (n/256) + byteOnes (n%256)

private theorem popBytes_eq (k n : ℕ) : popBytes k n = (Nat.digits 2 n).count 1 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases hn : n=0
    · subst n
      rfl
    · have hb : n%256 < 256 := Nat.mod_lt _ (by decide)
      have ht : byteOnes (n%256) = (Nat.digits 2 (n%256)).count 1 := byte_spec ⟨_, hb⟩
      simp only [popBytes, if_neg hn, ih, ht]
      have h := count_ones_append (n/256) 8 (n%256) hb
      rw [show (n/256)*2^8+n%256=n by omega] at h
      exact h.symm

private def fastWitness (s e k : ℕ) :=
  popBytes 72 (((2^e+s).descFactorial k)/k.factorial) % 2 == 0

private theorem fastWitness_eq (s e k : ℕ) : fastWitness s e k = isEvil ((2^e+s).choose k) := by
  simp only [fastWitness, isEvil, popBytes_eq, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

private def smallTable (i j : ℕ) :=
  !(i%2 == 1 && decide (i+1 < 2^j)) || (List.range' 1 (min 8 (i+1))).any (fastWitness i j)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem small_table (i : Fin 42) : ∀ j : Fin 70, smallTable i.val j.val = true := by
  rcases i with ⟨i,hi⟩
  dsimp only
  interval_cases i <;> decide +kernel

private theorem small_offset (s e : ℕ) (hs : s < 42) (ho : s%2=1) (hc : s+1<2^e) :
    ∃ k ∈ List.range' 1 (2^e+s), isEvil ((2^e+s).choose k) = true := by
  have widths : ∀ i : Fin 42, width i.val ≤ 46 := by decide +kernel
  have hw : width s ≤ 46 := widths ⟨s,hs⟩
  have checked (v : ℕ) (hv : v < 70) (hpos : s+1<2^v) :
      ∃ k, 1 ≤ k ∧ k ≤ min 8 (s+1) ∧ isEvil ((2^v+s).choose k) = true := by
    have h := small_table ⟨s,hs⟩ ⟨v,hv⟩
    simp only [smallTable,ho,beq_self_eq_true,decide_eq_true hpos, Bool.and_self,
      Bool.not_true, Bool.false_or, List.any_eq_true] at h
    obtain ⟨k,hk,hit⟩ := h
    have hh := List.mem_range'_1.mp hk
    exact ⟨k,hh.1,by omega, (fastWitness_eq s v k) ▸ hit⟩
  by_cases hd : e < width s
  · obtain ⟨k,hk,hb,hit⟩ := checked e (by omega) hc
    have := (le_min_iff.mp hb).2
    exact ⟨k,List.mem_range'_1.mpr ⟨hk,by omega⟩,hit⟩
  · have he : width s ≤ e := by omega
    let v := representative s e
    have hv : v < 70 := by dsimp [v, representative]; omega
    have hge : width s ≤ v := by dsimp [v, representative]; omega
    have hw' : s+1 < 2^(width s) := by
      calc
        s+1 ≤ (s+1)^8 := by simpa using (Nat.pow_le_pow_right (by omega : 0 < s+1) (by decide : 1 ≤ 8))
        _ < _ := Nat.lt_pow_succ_log_self (by decide) _
    obtain ⟨k,hk,hb,hit⟩ := checked v hv (lt_of_lt_of_le hw' (Nat.pow_le_pow_right (by decide) hge))
    have := (le_min_iff.mp hb).2
    exact ⟨k,List.mem_range'_1.mpr ⟨hk,by omega⟩,(low_period _ _ _ hb he).mpr hit⟩

/-- The finite range at each remaining offset before the binary blocks separate. -/
def H1 : Prop := ∀ e c s : ℕ, 1<c → c ≤ 2^e → Odd c → 2^(e+1) ≤ c*(c+1) →
  s+c=2^e → 43 ≤ s → e < Nat.log 2 ((s+1)^8)+1 → isEvil (2^e+s) = false →
  ∃ k ∈ List.range' 1 (2^e+s), isEvil ((2^e+s).choose k) = true

/-- Only residue classes where every representative low column fails need a higher witness. -/
def H2 : Prop := ∀ e c s : ℕ, 1<c → c ≤ 2^e → Odd c → 2^(e+1) ≤ c*(c+1) →
  s+c=2^e → 43 ≤ s → let t := Nat.log 2 ((s+1)^8)+1
  t ≤ e → isEvil (2^e+s) = false →
  (∀ k, 1 ≤ k → k ≤ min 8 (s+1) → isEvil ((2^((e-t)%24+t)+s).choose k) = false) →
  ∃ k, min 8 (s+1) < k ∧ k ≤ 2^e+s ∧ isEvil ((2^e+s).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro dense sparse e c hc hb ho hl hrow
  let s := 2^e-c
  have hs : s+c=2^e := Nat.sub_add_cancel hb
  have hrow_eq : 2^(e+1)-c=2^e+s := by rw [pow_succ]; omega
  rw [hrow_eq] at hrow ⊢
  have ep : e ≠ 0 := by rintro rfl; norm_num at hb; omega
  have hp2 := dvd_pow_self 2 ep
  have hos : s%2=1 := by obtain ⟨v,hv⟩ := ho; omega
  by_cases small : s < 42
  · exact small_offset s e small hos (by omega)
  have large : 43 ≤ s := by omega
  by_cases he : e < width s
  · exact dense e c s hc hb ho hl hs large he hrow
  have he' : width s ≤ e := by omega
  by_cases hit : ∃ k, 1 ≤ k ∧ k ≤ min 8 (s+1) ∧ isEvil ((2^(representative s e)+s).choose k) = true
  · obtain ⟨k,hk,hbound,hw⟩ := hit
    have hs' := (le_min_iff.mp hbound).2
    have hp : 0 < 2^e := by positivity
    exact ⟨k, List.mem_range'_1.mpr ⟨hk, by omega⟩, (low_period s e k hbound he').mpr hw⟩
  · obtain ⟨k,hlo,hhi,hw⟩ := sparse e c s hc hb ho hl hs large he' hrow (by
      intro k hk hbound
      cases hx : isEvil ((2^(representative s e)+s).choose k) with
      | false => exact hx
      | true => exact False.elim (hit ⟨k,hk,hbound,hx⟩))
    exact ⟨k, List.mem_range'_1.mpr ⟨by omega, by omega⟩, hw⟩

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H1_R1_H1_R2
