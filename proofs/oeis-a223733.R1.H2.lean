import OMAReductions.R_oeis_a223733_R1
import Mathlib
namespace TripleCertificate

abbrev Triple := ℕ × ℕ × ℕ
def weight (t : Triple) := t.1^2+t.2.1^2+t.2.2^2
def valid (B : ℕ) (t : Triple) : Bool := decide (0<t.1 ∧ t.1≤t.2.1 ∧ t.2.1≤t.2.2 ∧ weight t≤B ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)=1)
def triples (B R : ℕ) : List Triple := ((List.range (R+1)) ×ˢ ((List.range (R+1)) ×ˢ (List.range (R+1)))).filter (valid B)
lemma triples_nodup (B R : ℕ) : (triples B R).Nodup :=
  (List.nodup_range.product (List.nodup_range.product List.nodup_range)).filter _
lemma mem_triples (B R : ℕ) (t : Triple) : t ∈ triples B R ↔
  t.1≤R ∧ t.2.1≤R ∧ t.2.2≤R ∧ 0<t.1 ∧ t.1≤t.2.1 ∧ t.2.1≤t.2.2 ∧ weight t≤B ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)=1 := by
  rcases t with ⟨x,y,z⟩
  simp [triples,valid,List.mem_product, Nat.lt_succ_iff, and_assoc]
def weights (B R : ℕ) := (triples B R).map weight
def reps (n : ℕ) : Set Triple := {t | 0<t.1 ∧ t.1≤t.2.1 ∧ t.2.1≤t.2.2 ∧ weight t=n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)=1}
lemma reps_eq (B R n : ℕ) (hn : n≤B) (hB : B<(R+1)^2) :
    reps n = ↑(((triples B R).filter (fun t => weight t == n)).toFinset) := by
  ext t
  simp only [reps,Set.mem_setOf_eq,Finset.mem_coe,List.mem_toFinset,List.mem_filter,beq_iff_eq,mem_triples]
  constructor
  · rintro ⟨hx,hxy,hyz,hw,hg⟩
    have hz : t.2.2≤R := by
      by_contra! h
      have hp := Nat.pow_le_pow_left (show R+1≤t.2.2 by omega) 2
      unfold weight at hw
      omega
    exact ⟨⟨by omega,by omega,hz,hx,hxy,hyz,by omega,hg⟩,hw⟩
  · rintro ⟨⟨_,_,_,hx,hxy,hyz,_,hg⟩,hw⟩
    exact ⟨hx,hxy,hyz,hw,hg⟩
lemma reps_count (B R n : ℕ) (hn : n≤B) (hB : B<(R+1)^2) :
    (reps n).encard = ((weights B R).count n : ℕ∞) := by
  rw [reps_eq B R n hn hB, Set.encard_coe_eq_coe_finsetCard,
    List.toFinset_card_of_nodup ((triples_nodup B R).filter _)]
  simp [weights,List.count_eq_length_filter,List.filter_map,Function.comp_def]

def pack (b : Nat) (xs : List Nat) : Nat := (xs.map (fun x => b^x)).sum
def low (b n : Nat) (xs : List Nat) : Nat := (xs.map (fun x => if x<n then b^x else 0)).sum
def high (b n : Nat) (xs : List Nat) : Nat := (xs.map (fun x => if n<x then b^(x-n-1) else 0)).sum
lemma decomp (b n : Nat) (xs : List Nat) :
    pack b xs = low b n xs + b^n * xs.count n + b^(n+1)*high b n xs := by
  induction xs with
  | nil => simp [pack,low,high]
  | cons x xs ih =>
    simp only [pack,low,high,List.map_cons,List.sum_cons] at ih ⊢
    rw [List.count_cons]
    by_cases h : x<n
    · have hne : x≠n := by omega
      have hgt : ¬ n<x := by omega
      simp [h,hne,hgt]
      omega
    · by_cases he : x=n
      · subst x
        simp
        rw [ih]
        ring
      · have hgt : n<x := by omega
        have hp : b^x = b^(n+1)*b^(x-n-1) := by
          rw [←Nat.pow_add]
          congr 1
          omega
        simp [h,he,hgt]
        rw [hp,ih]
        ring
lemma low_bound (b n : Nat) (hb : 0<b) (hn : 0<n) (xs : List Nat) :
    low b n xs ≤ xs.length * b^(n-1) := by
  induction xs with
  | nil => simp [low]
  | cons x xs ih =>
    simp only [low,List.map_cons,List.sum_cons] at ih ⊢
    have h : (if x<n then b^x else 0) ≤ b^(n-1) := by
      split
      · exact Nat.pow_le_pow_right hb (by omega)
      · omega
    simp only [List.length_cons,Nat.add_mul,one_mul]
    omega
lemma low_lt (b n : Nat) (hb : 0<b) (xs : List Nat) (hl : xs.length<b) : low b n xs < b^n := by
  cases n with
  | zero => simp [low]
  | succ n =>
    have h := low_bound b (n+1) hb (by omega) xs
    have h' := Nat.mul_lt_mul_of_pos_right hl (pow_pos hb n)
    rw [Nat.pow_succ, Nat.mul_comm (b^n) b]
    simp only [Nat.add_sub_cancel] at h
    omega
def digit (b n v : Nat) : Nat := v / b^n % b
lemma digit_pack (b n : Nat) (hb : 0<b) (xs : List Nat) (hl : xs.length<b) :
    digit b n (pack b xs) = xs.count n := by
  have hlow := low_lt b n hb xs hl
  have hc : xs.count n < b := lt_of_le_of_lt List.count_le_length hl
  unfold digit
  rw [decomp b n xs, Nat.pow_succ]
  rw [show low b n xs + b^n * xs.count n + b^n * b * high b n xs =
      low b n xs + b^n * (xs.count n + b*high b n xs) by ring,
    Nat.add_mul_div_left _ _ (pow_pos hb _), Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
lemma weights_length (B R : Nat) : (weights B R).length ≤ (R+1)*(R+1)*(R+1) := by
  unfold weights triples
  rw [List.length_map]
  refine le_trans (List.length_filter_le _ _) ?_
  simp [List.length_product,Nat.mul_assoc]
def packedResult (B R b k : Nat) := ((List.range (B+1)).filter (fun n => (0<n) && (digit b n (pack b (weights B R)) == k))).length
lemma packed_eq (B R b k : Nat) (hB : B<(R+1)^2) (hb : (R+1)*(R+1)*(R+1)<b) :
    {n : ℕ | n≤B ∧ 0<n ∧ (reps n).encard=k}.ncard = packedResult B R b k := by
  have hs : {n : ℕ | n≤B ∧ 0<n ∧ (reps n).encard=k} =
      ↑(((List.range (B+1)).filter (fun n => (0<n) && (digit b n (pack b (weights B R)) == k))).toFinset) := by
    ext n
    simp only [Set.mem_setOf_eq,Finset.mem_coe,List.mem_toFinset,List.mem_filter,List.mem_range,
      Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Nat.lt_succ_iff]
    by_cases h : n≤B
    · simp [h,reps_count B R n h hB,digit_pack b n (by omega) _ (lt_of_le_of_lt (weights_length B R) hb)]
    · simp [h]
  rw [hs,Set.ncard_coe_finset,List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  rfl
def rowWeights (B R x : Nat) : List Nat := (((List.range (R+1)) ×ˢ (List.range (R+1))).map (fun yz => (x,yz)) |>.filter (valid B)).map weight
lemma weights_rows (B R : Nat) : weights B R = (List.range (R+1)).flatMap (rowWeights B R) := by
  have aux (xs : List Nat) : ((xs ×ˢ ((List.range (R+1)) ×ˢ (List.range (R+1)))).filter (valid B)).map weight = xs.flatMap (rowWeights B R) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.product_cons,List.filter_append,List.map_append,ih,List.flatMap_cons]; rfl
  exact aux _

lemma pack_append (b : Nat) (xs ys : List Nat) : pack b (xs++ys) = pack b xs + pack b ys := by
  simp [pack,List.map_append,List.sum_append]
def packStage (B R b : Nat) : Nat → Nat
 | 0 => 0
 | j+1 => packStage B R b j + pack b (rowWeights B R j)
lemma packStage_eq (B R b j : Nat) : packStage B R b j = pack b ((List.range j).flatMap (rowWeights B R)) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [packStage,ih,List.range_succ,List.flatMap_append,pack_append]; simp
lemma pack_weights_stage (B R b : Nat) : pack b (weights B R) = packStage B R b (R+1) := by rw [weights_rows,packStage_eq]

lemma row_empty (B R x : Nat) (h : B < 3*x^2) : rowWeights B R x = [] := by
  unfold rowWeights
  rw [List.map_eq_nil_iff,List.filter_eq_nil_iff]
  intro a ha hv
  obtain ⟨yz,_,rfl⟩ := List.mem_map.mp ha
  simp only [valid,weight] at hv
  have hv := of_decide_eq_true hv
  have hy := Nat.pow_le_pow_left hv.2.1 2
  have hz := Nat.pow_le_pow_left hv.2.2.1 2
  omega
lemma stage_stable (B R b x j : Nat) (hx : B < 3*x^2) :
    packStage B R b (x+j) = packStage B R b x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ,packStage,ih,row_empty B R (x+j) (by
      have h := Nat.pow_le_pow_left (show x≤x+j by omega) 2
      omega)]
    rfl
-- One kernel computation of the packed weight multiset over the 26 nonempty rows replaces the row-by-row hex certificates.
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem packed_certificate : packedResult 1885 43 131072 2 = 147 := by
  unfold packedResult
  rw [pack_weights_stage,show 43+1 = 26+18 by decide,stage_stable 1885 43 131072 26 18 (by decide)]
  decide +kernel
end TripleCertificate

theorem OMA.solution : OMA.R_oeis_a223733_R1.H2 := by
  change {n : ℕ | n ≤ 1885 ∧ 0<n ∧ (TripleCertificate.reps n).encard=2}.ncard = 147
  have hc2 : ((2 : ℕ) : ℕ∞) = 2 := by norm_num
  simpa only [hc2] using (TripleCertificate.packed_eq 1885 43 131072 2 (by decide) (by decide)).trans TripleCertificate.packed_certificate
