import OMAStatements.S_oeis_a203520

/-!
At n = 2326, the numerator has 11-adic valuation 266954 and the
denominator has valuation 266959. The numerator count uses a binary
trie of Fibonacci residues. Each step queries the additive inverse
of the new residue before inserting it, so each pair is counted once.
The count modulo 11^7 is zero, which also rules out every higher power.
-/
namespace FibSumCertificate

open Finset OMA.S_oeis_a203520

private inductive Counts where
  | empty
  | leaf (count : ℕ)
  | branch (even odd : Counts)

private def Counts.get : ℕ → Counts → ℕ → ℕ
  | 0, .leaf c, _ => c
  | d+1, .branch l r, x => if x % 2 = 0 then get d l (x / 2) else get d r (x / 2)
  | _, _, _ => 0

private def Counts.insert : ℕ → Counts → ℕ → Counts
  | 0, t, x => .leaf (get 0 t x + 1)
  | d+1, .branch l r, x =>
    if x % 2 = 0 then .branch (insert d l (x / 2)) r else .branch l (insert d r (x / 2))
  | d+1, _, x =>
    if x % 2 = 0 then .branch (insert d .empty (x / 2)) .empty
    else .branch .empty (insert d .empty (x / 2))

private def residue (q i : ℕ) := Nat.fastFib (i+2) % q

private def scan (q depth : ℕ) : ℕ → Counts × ℕ
  | 0 => (.empty, 0)
  | n+1 =>
    let (t, c) := scan q depth n
    let x := residue q n
    (t.insert depth x, c + t.get depth ((q-x)%q))

private theorem Counts.get_insert (depth : ℕ) (t : Counts) (x y : ℕ)
    (hx : x < 2^depth) (hy : y < 2^depth) :
    (t.insert depth x).get depth y = t.get depth y + if x = y then 1 else 0 := by
  induction depth generalizing t x y with
  | zero =>
    have he : x = y := by simp at hx hy; omega
    subst y
    cases t <;> simp [Counts.insert, Counts.get]
  | succ d ih =>
    rw [pow_succ] at hx hy
    have hx' : x/2 < 2^d := by omega
    have hy' : y/2 < 2^d := by omega
    by_cases ex : x % 2 = 0 <;> by_cases ey : y % 2 = 0 <;> cases t <;>
      simp only [Counts.insert, Counts.get, ex, ey, if_true, if_false,
        ih _ _ _ hx' hy', zero_add] <;> split_ifs <;> omega

private theorem scan_get (q depth : ℕ) (hq : q ≤ 2^depth) (hpos : 0 < q) (n y : ℕ)
    (hy : y < 2^depth) :
    (scan q depth n).1.get depth y =
      ∑ i ∈ range n, if residue q i = y then 1 else 0 := by
  induction n with
  | zero => cases depth <;> simp [scan, Counts.get]
  | succ n ih =>
    rw [sum_range_succ]
    change ((scan q depth n).1.insert depth (residue q n)).get depth y = _
    have hr : residue q n < 2^depth := by
      exact (Nat.mod_lt _ hpos).trans_le hq
    rw [Counts.get_insert _ _ _ _ hr hy, ih]

private theorem residue_eq (q i j : ℕ) (hq : 0 < q) :
    residue q j = (q-residue q i)%q ↔ q ∣ f (1+i) + f (1+j) := by
  have hf (a : ℕ) : f (1+a) = Nat.fastFib (a+2) := by
    rw [f, Nat.fastFib_eq]
    congr 1
    omega
  let x := residue q i
  let y := residue q j
  have hx : x < q := Nat.mod_lt _ hq
  have hy : y < q := Nat.mod_lt _ hq
  have hm : (q-x) + x = q := by omega
  have hh : x + y ≡ f (1+i) + f (1+j) [MOD q] := by
    rw [hf, hf]
    exact (Nat.mod_modEq _ _).add (Nat.mod_modEq _ _)
  change y = (q-x)%q ↔ _
  rw [← Nat.modEq_zero_iff_dvd]
  change y = (q-x)%q ↔ (f (1+i) + f (1+j)) % q = 0 % q
  rw [← (show (x+y)%q = _ from hh)]
  change y = (q-x)%q ↔ x + y ≡ 0 [MOD q]
  have he : x + (q-x) ≡ 0 [MOD q] := by
    rw [Nat.add_comm, hm, Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    rw [h]
    exact ((Nat.ModEq.refl x).add (Nat.mod_modEq _ _)).trans he
  · intro h
    have hh' := Nat.ModEq.add_left_cancel' x (h.trans he.symm)
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hy] using hh'

private def pairCount (q n : ℕ) : ℕ :=
  ∑ i ∈ range n, ∑ j ∈ range i, if q ∣ f (1+i) + f (1+j) then 1 else 0

private theorem scan_count (q depth : ℕ) (hq : q ≤ 2^depth) (hpos : 0 < q) (n : ℕ) :
    (scan q depth n).2 = pairCount q n := by
  induction n with
  | zero => simp [scan, pairCount]
  | succ n ih =>
    rw [pairCount, sum_range_succ]
    change (scan q depth n).2 + (scan q depth n).1.get depth ((q-residue q n)%q) = _
    rw [ih, scan_get q depth hq hpos _ _ ((Nat.mod_lt _ hpos).trans_le hq)]
    simp only [pairCount, residue_eq q _ _ hpos]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem computed :
    (scan 11 4 2326).2 = 242789 ∧
    (scan 121 7 2326).2 = 22071 ∧
    (scan 1331 11 2326).2 = 2007 ∧
    (scan 14641 14 2326).2 = 78 ∧
    (scan 161051 18 2326).2 = 6 ∧
    (scan 1771561 21 2326).2 = 3 ∧
    (scan 19487171 25 2326).2 = 0 := by decide +kernel

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem val_prod {α : Type} (s : Finset α) (g : α → ℕ)
    (hg : ∀ i ∈ s, g i ≠ 0) :
    padicValNat 11 (∏ i ∈ s, g i) = ∑ i ∈ s, padicValNat 11 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hgs : ∀ i ∈ s, g i ≠ 0 := fun i hi => hg i (mem_insert_of_mem hi)
    rw [prod_insert ha, sum_insert ha,
      padicValNat.mul (hg a (mem_insert_self _ _)) (prod_ne_zero_iff.mpr hgs), ih hgs]

private theorem f_pos (i : ℕ) : 0 < f i := Nat.fib_pos.mpr (by omega)

private theorem val_v (n : ℕ) :
    padicValNat 11 (v n) =
      ∑ i ∈ range n, ∑ j ∈ range i, padicValNat 11 (f (1+i) + f (1+j)) := by
  unfold v
  rw [val_prod _ _ (fun _ _ => prod_ne_zero_iff.mpr
    (fun _ _ => (Nat.add_pos_left (f_pos _) _).ne'))]
  simp_rw [val_prod _ _ (fun _ _ => (Nat.add_pos_left (f_pos _) _).ne')]
  rw [show Icc 1 n = Ico 1 (n+1) by ext i; simp only [mem_Icc, mem_Ico]; omega,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  apply sum_congr rfl
  intro i _
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

private theorem val_count (a : ℕ) (ha : a ≠ 0) (h : ¬ 11^7 ∣ a) :
    padicValNat 11 a =
      (if 11 ∣ a then 1 else 0) + (if 121 ∣ a then 1 else 0) +
      (if 1331 ∣ a then 1 else 0) + (if 14641 ∣ a then 1 else 0) +
      (if 161051 ∣ a then 1 else 0) + (if 1771561 ∣ a then 1 else 0) := by
  rw [padicValNat_dvd_iff_le ha] at h
  have step (e : ℕ) : (11^e ∣ a) ↔ e ≤ padicValNat 11 a := padicValNat_dvd_iff_le ha
  change padicValNat 11 a =
    (if 11^1 ∣ a then 1 else 0) + (if 11^2 ∣ a then 1 else 0) +
    (if 11^3 ∣ a then 1 else 0) + (if 11^4 ∣ a then 1 else 0) +
    (if 11^5 ∣ a then 1 else 0) + (if 11^6 ∣ a then 1 else 0)
  simp only [step]
  have hlt : padicValNat 11 a < 7 := by omega
  interval_cases padicValNat 11 a <;> decide

private theorem val_v_from_counts (n : ℕ) (hzero : pairCount (11^7) n = 0) :
    padicValNat 11 (v n) =
      pairCount 11 n + pairCount 121 n + pairCount 1331 n +
      pairCount 14641 n + pairCount 161051 n + pairCount 1771561 n := by
  have hpair (i j : ℕ) (hi : i ∈ range n) (hj : j ∈ range i) :
      ¬ 11^7 ∣ f (1+i) + f (1+j) := by
    intro h
    have hle :
        (if 11^7 ∣ f (1+i) + f (1+j) then 1 else 0) ≤ pairCount (11^7) n :=
      (single_le_sum (f := fun k => if 11^7 ∣ f (1+i) + f (1+k) then 1 else 0)
        (fun _ _ => Nat.zero_le _) hj).trans
        (single_le_sum (f := fun k => ∑ l ∈ range k,
          if 11^7 ∣ f (1+k) + f (1+l) then 1 else 0) (fun _ _ => Nat.zero_le _) hi)
    rw [if_pos h, hzero] at hle
    omega
  rw [val_v]
  calc
    _ = ∑ i ∈ range n, ∑ j ∈ range i,
        ((if 11 ∣ f (1+i) + f (1+j) then 1 else 0) +
         (if 121 ∣ f (1+i) + f (1+j) then 1 else 0) +
         (if 1331 ∣ f (1+i) + f (1+j) then 1 else 0) +
         (if 14641 ∣ f (1+i) + f (1+j) then 1 else 0) +
         (if 161051 ∣ f (1+i) + f (1+j) then 1 else 0) +
         (if 1771561 ∣ f (1+i) + f (1+j) then 1 else 0)) := by
      exact sum_congr rfl (fun i hi => sum_congr rfl (fun j hj =>
        val_count _ (Nat.add_pos_left (f_pos _) _).ne' (hpair i j hi hj)))
    _ = pairCount 11 n + pairCount 121 n + pairCount 1331 n +
        pairCount 14641 n + pairCount 161051 n + pairCount 1771561 n := by
      simp only [pairCount, sum_add_distrib]

private theorem val_v_at : padicValNat 11 (v 2326) = 266954 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := computed
  have hzero : pairCount (11^7) 2326 = 0 :=
    (scan_count 19487171 25 (by decide) (by decide) 2326).symm.trans h7
  have c1 := (scan_count 11 4 (by decide) (by decide) 2326).symm.trans h1
  have c2 := (scan_count 121 7 (by decide) (by decide) 2326).symm.trans h2
  have c3 := (scan_count 1331 11 (by decide) (by decide) 2326).symm.trans h3
  have c4 := (scan_count 14641 14 (by decide) (by decide) 2326).symm.trans h4
  have c5 := (scan_count 161051 18 (by decide) (by decide) 2326).symm.trans h5
  have c6 := (scan_count 1771561 21 (by decide) (by decide) 2326).symm.trans h6
  rw [val_v_from_counts _ hzero, c1, c2, c3, c4, c5, c6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem denom_computed : (∑ i ∈ range 2326, (i/11 + i/121 + i/1331)) = 266959 := by
  decide +kernel

private theorem val_d_eq (n : ℕ) (hn : n ≤ 2326) :
    padicValNat 11 (d n) = ∑ i ∈ range n, (i/11 + i/121 + i/1331) := by
  rw [d, val_prod _ _ (fun i _ => Nat.factorial_ne_zero i)]
  apply sum_congr rfl
  intro i hi
  rw [padicValNat_factorial (b := 4) (Nat.log_lt_of_lt_pow' (by decide) (by
    have := mem_range.mp hi
    exact (this.trans_le hn).trans (by decide)))]
  rw [show Ico 1 4 = {1, 2, 3} by decide]
  simp [add_assoc]

private theorem v_ne_zero (n : ℕ) : v n ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ _ => prod_ne_zero_iff.mpr
    (fun _ _ => (Nat.add_pos_left (f_pos _) _).ne'))

end FibSumCertificate

open FibSumCertificate in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a203520.main) := by
  intro h
  have hd := (padicValNat_dvd_iff_le (p := 11) (a := OMA.S_oeis_a203520.d 2326)
    (Finset.prod_ne_zero_iff.mpr (fun i _ => Nat.factorial_ne_zero i))).mpr
      (le_of_eq ((val_d_eq 2326 le_rfl).trans denom_computed).symm)
  have hv := (padicValNat_dvd_iff_le (v_ne_zero 2326)).mp
    (hd.trans (h 2326 (by decide)))
  rw [val_v_at] at hv
  omega
