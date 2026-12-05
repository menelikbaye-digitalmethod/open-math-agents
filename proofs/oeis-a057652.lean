import OMAStatements.S_oeis_a057652
/-!
Seven initial lucky-sieve stages impose periodic constraints on surviving values.
The residue certificate applies these constraints to selected differences
`n - 2^e`, refining the modulus at each step until no residue remains.
-/

namespace OMA.A057652Proof

open OMA.S_oeis_a057652

private def odds (t : ℕ) := (List.range t).map fun i => 2 * i + 1

private theorem drop_append (k i : ℕ) (a b : List ℕ) :
    dropEvery k i (a ++ b) = dropEvery k i a ++ dropEvery k (i + a.length) b := by
  induction a generalizing i with
  | nil => simp [dropEvery]
  | cons x xs ih =>
    simp only [List.cons_append, dropEvery, List.length_cons]
    rw [ih, show i + 1 + xs.length = i + (xs.length + 1) by omega]
    split <;> rfl

private theorem drop_length (k : ℕ) (a : List ℕ) :
    (dropEvery k 1 a).length = a.length - a.length / k := by
  induction a using List.reverseRecOn with
  | nil => simp [dropEvery]
  | append_singleton a x ih =>
    rw [drop_append]
    simp only [List.length_append, List.length_singleton, ih, dropEvery]
    rw [Nat.add_comm 1 a.length]
    split
    · rename_i h
      rw [Nat.succ_div_of_mod_eq_zero h]
      simp
    · rename_i h
      rw [Nat.succ_div_of_mod_ne_zero h]
      simp only [List.length_singleton]
      have := Nat.div_le_self a.length k
      omega

private theorem drop_subset (k i : ℕ) (a : List ℕ) : dropEvery k i a ⊆ a := by
  induction a generalizing i with
  | nil => simp [dropEvery]
  | cons x xs ih =>
    intro y hy
    simp only [dropEvery] at hy
    split at hy
    · exact List.mem_cons_of_mem _ (ih _ hy)
    · rcases List.mem_cons.mp hy with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons_of_mem _ (ih _ h)

private theorem sieve_subset (f j : ℕ) (a : List ℕ) : luckySieve f j a ⊆ a := by
  induction f generalizing j a with
  | zero => exact fun _ h => h
  | succ f ih =>
    intro x hx
    simp only [luckySieve] at hx
    split at hx
    · exact hx
    · exact drop_subset _ _ _ (ih _ _ hx)

private def passes : List ℕ → ℕ → Bool
  | [], _ => true
  | k :: ks, r => (r % k != 0) && passes ks (r - r / k)

private def steps : List ℕ → ℕ → List ℕ → Bool
  | [], _, _ => true
  | k :: ks, j, a => (a[j]? == some k) && steps ks (j + 1) (dropEvery k 1 a)

private theorem sieve_passes (ks : List ℕ) (f j x : ℕ) (p a : List ℕ)
    (hf : ks.length ≤ f) (hp : p <+: a) (hs : steps ks j p = true)
    (hx : x ∉ a) (hl : x ∈ luckySieve f j (a ++ [x])) :
    passes ks (a.length + 1) = true := by
  induction ks generalizing f j p a with
  | nil => rfl
  | cons k ks ih =>
    cases f with
    | zero => simp at hf
    | succ f =>
      simp only [steps, Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨b, rfl⟩ := hp
      have hj : j < p.length := by
        by_contra! h
        rw [List.getElem?_eq_none h] at hs
        simp at hs
      have hk : ((p ++ b) ++ [x])[j]? = some k := by
        rw [List.append_assoc, List.getElem?_append_left hj, hs.1]
      rw [luckySieve, hk] at hl
      change x ∈ luckySieve f (j + 1) (dropEvery k 1 ((p ++ b) ++ [x])) at hl
      rw [drop_append] at hl
      have hn : x ∉ dropEvery k 1 (p ++ b) := fun h => hx (drop_subset _ _ _ h)
      have hm : (1 + (p ++ b).length) % k ≠ 0 := by
        intro h
        simp only [dropEvery, h, if_true, List.append_nil] at hl
        exact hn (sieve_subset _ _ _ hl)
      have hl' : x ∈ luckySieve f (j + 1) (dropEvery k 1 (p ++ b) ++ [x]) := by
        simpa only [dropEvery, hm, if_false] using hl
      have hp' : dropEvery k 1 p <+: dropEvery k 1 (p ++ b) :=
        ⟨_, (drop_append _ _ _ _).symm⟩
      have hr := ih f (j + 1) _ _ (by simpa using hf) hp' hs.2 hn hl'
      rw [drop_length] at hr
      simp only [passes, Bool.and_eq_true, bne_iff_ne]
      constructor
      · simpa [Nat.add_comm] using hm
      · have hd := @Nat.succ_div_of_mod_ne_zero (p ++ b).length k
          (by simpa only [Nat.add_comm 1] using hm)
        rw [hd]
        convert hr using 2
        have := Nat.div_le_self (p ++ b).length k
        omega

private theorem odds_prefix {s t : ℕ} (h : s ≤ t) : odds s <+: odds t := by
  induction t with
  | zero => simp [show s = 0 by omega]
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact ⟨[], by simp⟩
    · exact (ih (by omega)).trans ⟨[2 * t + 1], by simp [odds, List.range_succ]⟩

private theorem lucky_odd {x : ℕ} (h : IsLucky x) : x % 2 = 1 := by
  have hx := sieve_subset _ _ _ h
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  omega

private def stages := [3, 7, 9, 13, 15, 21, 25]

private theorem lucky_passes {x : ℕ} {ks : List ℕ} (hx : 101 ≤ x)
    (h : IsLucky x) (hs : ks <+: stages) : passes ks ((x + 1) / 2) = true := by
  have ho := lucky_odd h
  have he : odds ((x + 1) / 2) = odds (x / 2) ++ [x] := by
    rw [show (x + 1) / 2 = x / 2 + 1 by omega]
    simp [odds, List.range_succ, show 2 * (x / 2) + 1 = x by omega]
  have hn : x ∉ odds (x / 2) := by
    intro hm
    obtain ⟨i, hi, heq⟩ := List.mem_map.mp hm
    simp only [List.mem_range] at hi
    omega
  have hp := odds_prefix (s := 50) (t := x / 2) (by omega)
  have hb : stages.length ≤ x := by unfold stages; simp; omega
  have hc : steps stages 1 (odds 50) = true := by decide
  change x ∈ luckySieve x 1 (odds ((x + 1) / 2)) at h
  rw [he] at h
  have hh := sieve_passes stages x 1 x _ _ hb hp hc hn h
  rw [show (odds (x / 2)).length + 1 = (x + 1) / 2 by simp [odds]; omega] at hh
  obtain ⟨rest, hr⟩ := hs
  rw [← hr] at hh
  clear hr hc hb hn hp he h ho hx
  generalize (x + 1) / 2 = r at *
  induction ks generalizing r with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.cons_append, passes, Bool.and_eq_true] at hh ⊢
    exact ⟨hh.1, ih _ hh.2⟩


-- A shift by a multiple of p preserves the divisibility tests when the
-- rank increment at each successive stage is divisible by that stage's divisor.
private def period : List ℕ → ℕ → Bool
  | [], _ => true
  | k :: ks, p => (k != 0) && (p % k == 0) && period ks (p - p / k)

private theorem passes_shift (ks : List ℕ) (p r q : ℕ) (h : period ks p = true) :
    passes ks (r + p * q) = passes ks r := by
  induction ks generalizing p r with
  | nil => rfl
  | cons k ks ih =>
    simp only [period, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    have hp : p = k * (p / k) := by
      have he := Nat.mod_add_div p k
      omega
    have he : r + p * q = r + k * (p / k * q) := by
      conv_lhs => rw [hp]
      rw [Nat.mul_assoc]
    have hm : (r + p * q) % k = r % k := by rw [he, Nat.add_mul_mod_self_left]
    have hd : (r + p * q) / k = r / k + p / k * q := by
      rw [he, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero h.1.1)]
    simp only [passes, hm, hd]
    rw [show r + p * q - (r / k + p / k * q) =
        (r - r / k) + (p - p / k) * q by
      rw [Nat.sub_mul]
      have h₁ := Nat.div_le_self r k
      have h₂ := Nat.mul_le_mul_right q (Nat.div_le_self p k)
      omega]
    rw [ih _ _ h.2]

private def survives (ks : List ℕ) (x : ℕ) : Bool :=
  (x % 2 == 1) && passes ks ((x + 1) / 2)

private theorem survives_mod (ks : List ℕ) (p x : ℕ) (h : period ks p = true) :
    survives ks (x % (2 * p)) = survives ks x := by
  let y := x % (2 * p)
  let z := x / (2 * p)
  have he : x = y + 2 * (p * z) := by
    rw [← Nat.mul_assoc]
    exact (Nat.mod_add_div x (2 * p)).symm
  change survives ks y = survives ks x
  rw [he]
  have hd : (y + 2 * (p * z) + 1) / 2 = (y + 1) / 2 + p * z := by
    rw [show y + 2 * (p * z) + 1 = y + 1 + 2 * (p * z) by omega]
    exact Nat.add_mul_div_left _ _ (by decide)
  simp only [survives, Nat.add_mul_mod_self_left, hd, passes_shift _ _ _ _ h]

private theorem diff_mod (n a m : ℕ) (ha : a ≤ n) (hm : 0 < m) :
    (n - a) % m = (n % m + m - a % m) % m := by
  apply Nat.ModEq.add_right_cancel (Nat.mod_modEq a m).symm
  change (n - a + a) % m = ((n % m + m - a % m) + a % m) % m
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel (by have := Nat.mod_lt a hm; omega)]
  simp

private def liftResidues (m p : ℕ) (rs : List ℕ) : List ℕ :=
  (List.range (m / p)).flatMap fun i => rs.map fun r => r + p * i

private theorem mem_lift {n m p : ℕ} {rs : List ℕ} (hp : 0 < p)
    (hd : p ∣ m) (hm : 0 < m) (hn : n % p ∈ rs) :
    n % m ∈ liftResidues m p rs := by
  have hi : n % m / p < m / p := by
    apply (Nat.div_lt_iff_lt_mul hp).2
    rw [Nat.div_mul_cancel hd]
    exact Nat.mod_lt n hm
  apply List.mem_flatMap.mpr
  refine ⟨n % m / p, List.mem_range.mpr hi, List.mem_map.mpr ?_⟩
  refine ⟨n % p, hn, ?_⟩
  rw [← Nat.mod_mod_of_dvd n hd, Nat.mod_add_div]

private def screen (p t : ℕ) (ks es rs : List ℕ) : List ℕ :=
  (liftResidues (2 * t) p rs).filter fun r =>
    es.all fun e => survives ks ((r + 2 * t - 2 ^ e % (2 * t)) % (2 * t))

private theorem screen_mem {n p t : ℕ} {ks es rs : List ℕ}
    (hp : 0 < p) (ht : 0 < t) (hd : p ∣ 2 * t)
    (hk : ks <+: stages) (hper : period ks t = true)
    (hl : ∀ e ∈ es, 101 ≤ n - 2 ^ e ∧ IsLucky (n - 2 ^ e))
    (hn : n % p ∈ rs) : n % (2 * t) ∈ screen p t ks es rs := by
  have hm : 0 < 2 * t := by omega
  refine List.mem_filter.mpr ⟨mem_lift hp hd hm hn, List.all_eq_true.mpr ?_⟩
  intro e he
  obtain ⟨hb, hs⟩ := hl e he
  rw [← diff_mod n _ _ (by omega) hm, survives_mod _ _ _ hper]
  simp [survives, lucky_odd hs, lucky_passes hb hs hk]

private structure Screen where
  halfModulus : ℕ
  stageCount : ℕ
  exponents : List ℕ

private def screens : List Screen :=
  [⟨3, 1, [1, 2]⟩,
   ⟨21, 2, [1, 2, 3, 4, 5]⟩,
   ⟨63, 3, [1, 2, 4]⟩,
   ⟨819, 4, [1, 2, 3, 4, 5, 6, 7]⟩,
   ⟨4095, 5, [7, 2, 5, 4, 3]⟩,
   ⟨12285, 6, [4, 16, 28, 7, 19, 31, 3, 15, 27, 2, 14, 26]⟩,
   ⟨61425, 7, [1, 6, 8, 9, 11, 30, 32, 33, 35, 54, 57, 78, 80, 81, 83,
               2, 4, 5, 10, 22, 28, 29, 34, 52, 53, 70, 76, 77, 82, 124]⟩]

private def runScreens (p : ℕ) (rs : List ℕ) : List Screen → List ℕ
  | [] => rs
  | s :: ss =>
    runScreens (2 * s.halfModulus)
      (screen p s.halfModulus (stages.take s.stageCount) s.exponents rs) ss

private def valid (p : ℕ) : List Screen → Bool
  | [] => true
  | s :: ss =>
    (s.halfModulus != 0) && (2 * s.halfModulus % p == 0) &&
    period (stages.take s.stageCount) s.halfModulus &&
    s.exponents.all (fun e => (e != 0) && (e ≤ 124)) &&
    valid (2 * s.halfModulus) ss

private theorem run_nonempty {n p : ℕ} {rs : List ℕ} {ss : List Screen}
    (hp : 0 < p) (hv : valid p ss = true)
    (hl : ∀ e : ℕ, 0 < e → e ≤ 124 → 101 ≤ n - 2 ^ e ∧ IsLucky (n - 2 ^ e))
    (hr : n % p ∈ rs) : (runScreens p rs ss) ≠ [] := by
  induction ss generalizing p rs with
  | nil =>
    intro he
    change rs = [] at he
    subst rs
    exact List.not_mem_nil hr
  | cons s ss ih =>
    simp only [valid, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hv
    obtain ⟨⟨⟨⟨ht, hd⟩, hper⟩, he⟩, hv⟩ := hv
    have hm : 0 < 2 * s.halfModulus := by omega
    apply ih hm hv
    refine screen_mem hp (Nat.pos_of_ne_zero ht) (Nat.dvd_iff_mod_eq_zero.mpr hd)
      (List.take_prefix _ _) hper ?_ hr
    intro e hem
    have hh := List.all_eq_true.mp he e hem
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hh
    exact hl e (Nat.pos_of_ne_zero hh.1) hh.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem certificate : runScreens 1 [0] screens = [] := by decide

private theorem bounded {n : ℕ} (hn : n ∈ S) : n < 2 ^ 124 + 101 := by
  by_contra! hb
  have hl (e : ℕ) (he : 0 < e) (hle : e ≤ 124) :
      101 ≤ n - 2 ^ e ∧ IsLucky (n - 2 ^ e) := by
    have hpow : (2 : ℕ) ^ e ≤ 2 ^ 124 := Nat.pow_le_pow_right (by decide) hle
    have hlo : 1 < (2 : ℕ) ^ e := one_lt_pow₀ (by decide) (by omega)
    exact ⟨by omega, hn e hlo (by omega)⟩
  exact run_nonempty (p := 1) (rs := [0]) (ss := screens)
    (by decide) (by decide) hl (by simp [Nat.mod_one]) certificate

theorem finite : S.Finite :=
  (Set.finite_Iio (2 ^ 124 + 101)).subset fun _ h => bounded h

end OMA.A057652Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a057652.main := OMA.A057652Proof.finite
